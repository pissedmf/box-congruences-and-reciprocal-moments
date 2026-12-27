module

public import BeyondBox.GranvilleTwists.Lines
public import BeyondBox.GranvilleTwists.Orbit

/-!
# The actual integral symmetry family
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

/-- Signed translations preserving every integral value of the polynomial. -/
abbrev IGroup (f : ℤ[X]) :=
  {g : ℤ × ℤ // (g.1 = 1 ∨ g.1 = -1) ∧ ∀ z, f.eval (g.1 * z + g.2) = f.eval z}

variable (f : ℤ[X])

instance : Nonempty (IGroup f) := ⟨⟨(1, 0), Or.inl rfl, by simp⟩⟩

theorem finite_iGroup (hf : 0 < f.natDegree) : Finite (IGroup f) := by
  let s : Finset ℤ := {1, -1}
  let t := (f - C (f.eval 0)).roots.toFinset
  have hs (g : IGroup f) : g.val.1 ∈ s := by simpa [s] using g.property.1
  have ht (g : IGroup f) : g.val.2 ∈ t := by
    apply Multiset.mem_toFinset.mpr
    refine mem_roots_sub_C'.mpr ⟨?_, by simpa using g.property.2 0⟩
    intro h
    rw [h, natDegree_C] at hf
    exact Nat.lt_irrefl _ hf
  apply Finite.of_injective (fun g : IGroup f ↦
    ((⟨g.val.1, hs g⟩ : ↥s), (⟨g.val.2, ht g⟩ : ↥t)))
  intro g h hgh
  exact Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.val) hgh)
    (congrArg (fun z ↦ z.2.val) hgh))

def iMove (g : IGroup f) (x : IArg f) : IArg f :=
  ⟨g.val.1 * x.val + g.val.2, by rw [g.property.2]; exact x.property⟩

/-- Two distinct maps of this family agree on at most one argument. -/
def integralFamily : Symmetries (IArg f) (IGroup f) (kernel ∘ iValue f) where
  move := iMove f
  preserve g x := by simp only [Function.comp_apply, iValue, iMove, g.property.2]
  coincidence g h hgh := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    have ex : g.val.1 * x.val + g.val.2 = h.val.1 * x.val + h.val.2 :=
      congrArg Subtype.val (show iMove f g x = iMove f h x from hx)
    have ey : g.val.1 * y.val + g.val.2 = h.val.1 * y.val + h.val.2 :=
      congrArg Subtype.val (show iMove f g y = iMove f h y from hy)
    by_contra hxy
    have he : g.val.1 = h.val.1 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr (show x.val ≠ y.val from
        fun h ↦ hxy (Subtype.ext h)))
      linarith only [ex, ey]
    rw [he] at ex
    exact hgh (Subtype.ext (Prod.ext he (add_left_cancel ex)))

theorem no_line {f : ℤ[X]} (hf : 1 < (complexForm f).roots.toFinset.card)
    {x y : IArg f} (h : (integralFamily f).collision (x,y)) {m l : ℕ} (hm : 0 < m) :
    ¬ OnLine f m l x.val y.val := by
  intro line
  obtain ⟨s, t, hs, ht, he⟩ := line.symmetry hf hm
  exact h.2 ⟨(s,t), hs, ht⟩ (Subtype.ext he)

end BeyondBox.GranvilleTwists
