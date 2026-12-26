module

public import BeyondBox.Size.Equation

/-!
# The Laurent span contains the original coordinate tables
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {K : Type} [Field K] {r : ℕ}
  {D : Scale K} {A : Subfield K} {x z : K} {S : Set K} {T : D.Res}

theorem expand {p : K[X]} {b l u : ℕ} (hz : z ≠ 0)
    (h : ∀ i, p.coeff i ∈ A) (hd : p.natDegree ≤ b+u) (hb : b ≤ l) :
    p.eval z / z^b ∈ space A z l u 1 := by
  let M := space A z l u 1
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),sum_div]
  refine M.sum_mem ?_
  intro i hi
  rw [mem_range] at hi
  have hI : (i:ℤ)-b ∈ band l u 1 := by
    rw [band,mem_Icc,Nat.cast_one,neg_mul,one_mul,one_mul]
    omega
  have he : z^((i:ℤ)-b) ∈ M := Submodule.subset_span ⟨⟨_,hI⟩,rfl⟩
  rw [mul_div_assoc,← zpow_natCast z i,← zpow_natCast z b,← zpow_sub₀ hz]
  exact M.smul_mem (⟨_,h i⟩ : A) he

namespace Equation

variable (Q : Equation D A z S)

def fits (l u : ℕ) : Prop :=
  Q.b ≤ l ∧ ∀ j,
    ((Q.base j:K[X]).natDegree ≤ Q.b+u ∧ ∀ i, (Q.base j:K[X]).coeff i ∈ A) ∧
    ((Q.move j).natDegree ≤ u ∧ ∀ i, (Q.move j).coeff i ∈ A)

theorem short {l u : ℕ} (h : Q.fits l u) (hz : z ≠ 0) (j) :
    Q.point j ∈ space A z l u 1 := by
  obtain ⟨⟨hd,ha⟩,hu,hb⟩ := h.2 j
  apply (space A z l u 1).add_mem (expand hz ha hd h.1)
  simpa using expand (u := u) hz hb (by simpa using hu : (Q.move j).natDegree ≤ 0+u)
    (Nat.zero_le l)

end Equation

end BeyondBox.Size
