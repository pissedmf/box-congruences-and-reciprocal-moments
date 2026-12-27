module

public import BeyondBox.TwistProjection.Charge

/-!
# An uncharged direction forces the primitive free-line formula
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistProjection

open TwistAsymptotic

variable {A B : ℤ} {h : 4*A^3+27*B^2 ≠ 0} {d : ℕ} {c X : ℝ}

namespace Coordinates

variable (D : Coordinates h d) {P : D.G}

/-- All smaller rescaled rows belong to the same saturated subgroup.
Its coefficient, generator, labels and membership law are constructed
before applying the signed-to-unsigned lemma. -/
theorem primitive_row (hd : d ∈ positiveTwists X) (hc : 0 < c)
    (hq : D.Quadratic) (ht : BranchOnly h d) (hp : D.q P ≠ 0)
    (hs : (rescale (rows A B) c X 1 d).Nonempty)
    (hon : ∀ Q : D.G, D.H Q ≤ c*Real.log d → Q ∈ axis D.q P) :
    PrimitiveRow (branchCount A B) (c*Real.log d)
      (fun k => rescale (rows A B) c X k d) (canonicalHeight A B d) := by
  let L := axis D.q P
  obtain ⟨a,⟨u,hu⟩,ha⟩ := axis_coordinate hp
  have hn (Q : L) (h : a Q ≠ 0) : D.q Q.val ≠ 0 := mt (ha Q).mpr h
  let T (i : Fin (branchCount A B)) : L :=
    ⟨D.branch (labels A B i),kernel_axis P (D.branch_kernel _)⟩
  have hk (Q : L) : a Q = 0 ↔ ∃ i, T i = Q := by
    rw [ha,D.kernel_exact ht]
    refine exists_congr fun i => ?_
    change (T i).val = Q.val ↔ T i = Q
    exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  have hx (n : ℕ) (hn' : 0 < n) (x : ℚ) :
      x ∈ rescale (rows A B) c X n d ↔
        ∃ Q : L, a Q ≠ 0 ∧ D.x Q.val = x ∧ D.H Q.val ≤ c*Real.log d / (n : ℝ)^2 := by
    rw [D.row_iff hd hq]
    constructor
    · rintro ⟨Q,hQ,hx,hb⟩
      have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast (positiveTwists_mem.mp hd).1
      have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn'
      have hl := hb.trans (div_le_self (mul_nonneg hc.le (Real.log_nonneg hd₁))
        (one_le_pow₀ hn₁))
      let R : L := ⟨Q,hon Q hl⟩
      exact ⟨R,mt (ha R).mp hQ,hx,hb⟩
    · rintro ⟨Q,hQ,hx,hb⟩
      exact ⟨Q.val,hn Q hQ,hx,hb⟩
  have hnu := hn u (by rw [hu]; decide)
  let S : SignedLine L (branchCount A B) (c*Real.log d)
      (fun k => rescale (rows A B) c X k d) := {
    coefficient := a
    generator := u
    primitive := hu
    torsion := T
    injective := fun _ _ e => (labels A B).injective (D.branch_injective (congrArg Subtype.val e))
    kernel := hk
    x := fun Q => D.x Q.val
    height := fun Q => D.H Q.val
    generator_pos := D.height_positive hd hq hnu
    opposite := fun Q => D.opposite Q.val
    detects := by
      intro U V hU hV e
      exact (D.detects (positiveTwists_mem.mp hd).1
        (D.nonzero_of_q (hn U hU)) (D.nonzero_of_q (hn V hV)) e).imp
          (fun he => Subtype.ext he) (fun he => Subtype.ext he)
    symmetric := fun Q => D.symmetric Q.val
    invariant := fun Q i => D.branch_invariant hq Q.val (labels A B i)
    quadratic := fun Q n => hq n Q.val
    mem := hx }
  exact S.primitiveRow (D.H_eq (D.nonzero_of_q hnu)).symm hs

theorem dichotomy (hd : d ∈ positiveTwists X) (hc : 0 < c)
    (hq : D.Quadratic) (ht : BranchOnly h d) (hs : (rescale (rows A B) c X 1 d).Nonempty) :
    PrimitiveRow (branchCount A B) (c*Real.log d)
      (fun k => rescale (rows A B) c X k d) (canonicalHeight A B d) ∨
      ∀ x ∈ rescale (rows A B) c X 1 d, ∃ y, ((d,x),y) ∈ charged h c X := by
  by_cases he : ∀ x ∈ rescale (rows A B) c X 1 d, ∃ y, ((d,x),y) ∈ charged h c X
  · exact Or.inr he
  push Not at he
  obtain ⟨x,hx,hnot⟩ := he
  obtain ⟨P,hp,rfl,hb⟩ := (D.full_row hd hq x).mp hx
  refine Or.inl (D.primitive_row hd hc hq ht hp hs ?_)
  intro Q hh
  by_contra ho
  exact hnot _ (D.charge hd hc hp hb ho hh)

end Coordinates
end BeyondBox.TwistProjection
