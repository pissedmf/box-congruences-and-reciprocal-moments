module

public import BeyondBox.SparseApplications.Curve

/-!
# Plane equations, multiplicities and vertical control on every slice
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Slicing
open scoped Classical

namespace BeyondBox.SparseApplications

namespace Projection

variable {ι : Type*} {p n m d r J k : ℕ} [Fact p.Prime] {linear : Bool}
  {V E : Finset (ι → ZMod p)} {S : Finset (ZMod p)}
  {f : (ι → ZMod p) → Coord n → ZMod p}
  {Q : MvPolynomial (Fin n) (ZMod p)}

def first (f : (ι → ZMod p) → Coord n → ZMod p) (x : ι → ZMod p) (i : Fin n) :=
  f x (.inl i)

def last (f : (ι → ZMod p) → Coord n → ZMod p) (x : ι → ZMod p) (i : Fin 2) :=
  f x (.inr i)

/-- A nonvertical chart of the projected hypersurface. The coefficient
of u^d is independent of both the slice and the vertical line. -/
structure Planes (V : Finset (ι → ZMod p)) (f : (ι → ZMod p) → Coord n → ZMod p)
    (Q : MvPolynomial (Fin n) (ZMod p)) (d r : ℕ) (linear : Bool) where
  F : (Fin n → ZMod p) → MvPolynomial (Fin 2) (ZMod p)
  degree : ∀ t, (F t).totalDegree ≤ d
  image : ∀ x ∈ V, MvPolynomial.eval (last f x) (F (first f x)) = 0
  lead : ZMod p
  top : lead ≠ 0
  lower : (Fin n → ZMod p) → ZMod p → Fin d → ZMod p
  expansion : ∀ t z, MvPolynomial.eval z (F t) =
    lead * (z 0)^d + ∑ j, lower t (z 1) j * (z 0)^j.val
  general : ∀ t, MvPolynomial.eval t Q ≠ 0 →
    ∃ G : CurveData [F t] d r, G.places = 1 → linear = true

def vertical (a : ZMod p) (c : Fin d → ZMod p) :=
  C a * X^d + ∑ j, C (c j) * X^j.val

theorem vertical_degree {a : ZMod p} (ha : a ≠ 0) (c : Fin (m+1) → ZMod p) :
    vertical a c ≠ 0 ∧ (vertical a c).natDegree ≤ m+1 := by
  have h : (vertical a c).natDegree = m+1 := by
    unfold vertical
    rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_C_mul_X_pow _ _ ha]
    rw [natDegree_C_mul_X_pow _ _ ha]
    exact Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt))
  exact ⟨ne_zero_of_natDegree_gt (by rw [h]; exact Nat.succ_pos _),h.le⟩

def Fibres (V : Finset (ι → ZMod p))
    (f : (ι → ZMod p) → Coord n → ZMod p) (d : ℕ) :=
  ∀ z, (V.filter fun x => f x = z).card ≤ d

theorem fibres_comp {g : (Coord n → ZMod p) → Coord n → ZMod p}
    (hf : Fibres V f d) (hg : Function.Injective g) :
    Fibres V (g ∘ f) d := by
  intro z
  by_cases h : ∃ y, g y = z
  · obtain ⟨y,rfl⟩ := h
    refine (card_le_card ?_).trans (hf y)
    intro x h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,hg (mem_filter.mp h).2⟩
  simp only [not_exists] at h
  have e : (V.filter fun x => (g ∘ f) x = z) = ∅ := by
    ext x
    simp [h]
  rw [e,card_empty]
  exact Nat.zero_le _

theorem data (A : Planes V f Q (m+1) r linear) (hf : Fibres V f (m+1))
    (hq : Q ≠ 0) (hd : Q.totalDegree ≤ J) (he : E ⊆ V) (hs : S.Nonempty)
    (hx : ∀ x ∈ E, ∀ j, f x j ∈ S) (k : ℕ) :
    ∃ G : Data S E n k (m+1) r J linear ((m+1 : ℕ) : ℝ), ∀ x ∈ E,
      (∀ i, (G.s x i).val = first f x i) ∧ ∀ j, G.y x j = last f x j := by
  obtain ⟨z,hz⟩ := hs
  let s (x) (i) : S := if h : x ∈ E then ⟨first f x i,hx x h (.inl i)⟩ else ⟨z,hz⟩
  have hval (x) (h : x ∈ E) : Subtype.val ∘ s x = first f x := by
    funext i
    simp [s,h]
  let R (t : Fin n → S) v := vertical A.lead (A.lower (Subtype.val ∘ t) v)
  refine ⟨⟨s,last f,fun x h j => hx _ h (.inr j),?_,R,Q,hq,hd,
    fun _ _ _ => vertical_degree A.top _,?_,?_⟩,fun x h =>
      ⟨fun i => congrFun (hval _ h) i,fun _ => rfl⟩⟩
  · intro t y
    apply Nat.cast_le.mpr
    refine (card_le_card ?_).trans (hf (Sum.elim (Subtype.val ∘ t) y))
    intro x h
    obtain ⟨h,hy⟩ := mem_filter.mp h
    obtain ⟨h,ht⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨he h,funext ?_⟩
    rintro (i|j)
    · rw [← ht]
      exact (congrFun (hval _ h) i).symm
    exact congrFun hy j
  · intro x h
    have hh := A.image x (he h)
    rw [A.expansion] at hh
    simpa only [R,vertical,hval _ h,eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_finsetSum]
      using hh
  intro t ht
  obtain ⟨G,hG⟩ := A.general _ ht
  refine ordinary G hG (by simpa using A.degree (Subtype.val ∘ t)) ?_
  intro y hy
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hy
  obtain ⟨h,ht'⟩ := mem_filter.mp hx'
  intro H hH
  obtain rfl := List.mem_singleton.mp hH
  rw [← ht',hval x h]
  exact A.image _ (he h)

end Projection

end BeyondBox.SparseApplications
