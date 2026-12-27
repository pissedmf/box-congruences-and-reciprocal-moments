module

public import BeyondBox.TupleBudgets.Double
public import BeyondBox.TupleBudgets.Fair

/-!
# Absorption of higher powers on the primary failure scale
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TupleBudgets

open BeyondBox.SiftTuples Real Filter

open scoped Function

variable {ι : Type*} [Fintype ι] {X K : ℕ} {D : Box ι} {A η L : ℝ}

theorem plan_lower (B : Plan) (hL : 1 ≤ L) (hk : 0 < K)
    (h : ∀ j ∈ indexedUnion B.L, (2:ℝ)^(j+1) ≤ L) :
    L⁻¹ ≤ ∏ r : Fin 4, listShare K (B.L (Sum.inl r)).card := by
  refine single_lower hL hk (fun r => B.L (Sum.inl r))
    (fun _ _ he => B.lists (fun ht => he (Sum.inl.inj ht))) ?_
  intro j hj
  let : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)
  obtain ⟨r,_,hr⟩ := mem_biUnion.mp hj
  exact h j (mem_biUnion.mpr ⟨Sum.inl r,mem_univ _,hr⟩)

theorem primary_lower (h : Geometry D L A η X) (hL : 1 ≤ L) (hk : 0 < K) :
    L ^ (-((Fintype.card ι:ℝ)+1)) ≤ D.shareFor K (Sum.inl : Fin 4 → Lists) := by
  have hb (i : ι) : ∀ j ∈ indexedUnion (D.rest i).L, (2:ℝ)^(j+1) ≤ L := by
    intro j hj
    rcases (h.others i).size with hem | ⟨u,_,hu,hj',_⟩
    · let : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)
      obtain ⟨r,_,hr⟩ := mem_biUnion.mp hj
      simp [hem] at hr
    · exact (hj' j hj).trans hu
  have hh := plan_lower D.large hL hk
    (fun j hj => (h.largest.high j hj).trans
      (Real.rpow_le_self_of_one_le hL (by norm_num : (1:ℝ)/2 ≤ 1)))
  have hp : 0 < L := zero_lt_one.trans_le hL
  rw [Real.rpow_neg hp.le,Real.rpow_add_one hp.ne',Real.rpow_natCast,
    mul_inv_rev,← inv_pow,← card_univ,← prod_const]
  refine mul_le_mul hh (prod_le_prod₀ (fun _ _ => inv_nonneg.mpr hp.le)
    (fun i _ => plan_lower (D.rest i) hL hk (hb i))) ?_ ((inv_nonneg.mpr hp.le).trans hh)
  exact prod_nonneg fun _ _ => inv_nonneg.mpr hp.le

/-- The power charge can be charged to the very same rare mass.
F is any fixed loss exponent for the enclosing integer volume. -/
theorem charge_eventually (ι : Type*) [Fintype ι] (F η : ℝ) {K : ℕ} (hk : 0 < K) :
    ∀ᶠ L : ℝ in atTop, ∀ {D : Box ι} {A X}, Geometry D L A η X →
      exp L ≤ D.size * L ^ F →
      exp (3*L/4) ≤ D.size * D.shareFor K (Sum.inl : Fin 4 → Lists) * L ^ (-(η/2)) := by
  let e := (Fintype.card ι:ℝ) + 1
  filter_upwards [eventually_ge_atTop (1:ℝ),
    log_small (η := 1) (by norm_num) (F+e+η/2) (by norm_num : (0:ℝ)<1/4)] with L hL h
  intro D A X g hv
  have hp := zero_lt_one.trans_le hL
  rw [Real.rpow_one] at h
  have hh : exp (3*L/4) ≤ exp L * L ^ (-(F+e+η/2)) := by
    rw [Real.rpow_def_of_pos hp,← exp_add,exp_le_exp]
    linarith
  refine le_trans (hh.trans (mul_le_mul_of_nonneg_right hv (by positivity))) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (primary_lower g hL hk) D.size_nonneg) (by positivity))
  rw [mul_assoc,← Real.rpow_add hp,mul_assoc,← Real.rpow_add hp]
  exact le_of_eq (by unfold e; congr 2; ring)

end BeyondBox.TupleBudgets
