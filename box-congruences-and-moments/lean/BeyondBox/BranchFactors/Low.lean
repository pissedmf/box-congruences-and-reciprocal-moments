module

public import BeyondBox.BranchFactors.Height

/-!
# Discarding large repeated factors in a height ball
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BranchFactors

variable {τ : Type*} {A : Reduced τ} {u α C : ℝ} {S : ℝ → Finset τ}

/-- A version for W also suitable when comparing covers of different branch counts. -/
theorem low_tail (hy : Dyadic A.h A.W) (hu : 0 < u) (ha : 0 < α)
    (hg : α ≤ 2*u) (hc : 0 < C)
    (hall : ∀ᶠ T : ℝ in atTop, ∀ t ∈ S T, A.h t ≤ T ^ u ∧ T ^ α ≤ C * A.W t) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
      ((S T).card : ℝ) ≤ K * T^(2*u-α+ε) := by
  intro ε he
  let η := ε/(2*u)
  have hη : 0 < η := by unfold η; positivity
  have hη' : u*η + u*η = ε := by unfold η; field_simp; ring
  obtain ⟨B,hB,hb⟩ := hy η hη
  obtain ⟨N,hN⟩ := A.finite 4
  let M := max (N:ℝ) (B*(1+C))
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans (le_max_left _ _)
  have hp := packingCost_pos hη
  refine ⟨packingCost η*M,by positivity,?_⟩
  filter_upwards [hall,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop C)] with T hh ht hT
  have hpT : 0 < T := by linarith
  have hP := one_le_rpow ht hu.le
  have h1 := one_le_rpow ht (sub_nonneg.mpr hg)
  have h2 := one_le_rpow hP hη.le
  let b := M * (T ^ u) ^ η * T ^ (2*u-α)
  have hb₀ : 0 ≤ b := by unfold b; positivity
  have hblock : ∀ H : ℝ, 1 ≤ H → H ≤ T ^ u → ∀ U ⊆ S T,
      (∀ t ∈ U, H ≤ A.h t ∧ A.h t < 2 * H) → (U.card : ℝ) ≤ b := by
    intro H hH hu' U his hU
    rcases le_total H 2 with hl|hl
    · have hN' : U.card ≤ N :=
        hN U fun t ht => by linarith [(hU t ht).2]
      exact le_trans (by exact_mod_cast hN' : (U.card:ℝ) ≤ N)
        ((le_max_left _ _).trans (le_trans (le_mul_of_one_le_right hM h2)
          (le_mul_of_one_le_right (by positivity) h1)))
    · have hY := (one_le_div hc).mpr hT
      have hmain : H^2 / (T^α/C) ≤ C * T ^ (2*u-α) := by
        calc
          _ ≤ (T ^ u)^2 / (T ^ α/C) := div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by linarith) hu' _) (by positivity)
          _ = _ := by
            rw [rpow_sub hpT,mul_comm (2:ℝ) u,rpow_mul hpT.le,rpow_two]
            field_simp
      have hx : 1 + H^2 / (T^α/C) ≤ (1+C) * T ^ (2*u-α) := by
        rw [add_mul,one_mul]
        exact add_le_add h1 hmain
      have hW : ∀ t ∈ U, H ≤ A.h t ∧ A.h t < 2 * H ∧ T ^ α / C ≤ A.W t := by
        intro t hx
        refine ⟨(hU t hx).1,(hU t hx).2,(div_le_iff₀ hc).mpr ?_⟩
        rw [mul_comm]
        exact (hh t (his hx)).2
      calc
        _ ≤ B * H^η * (1+H^2/(T^α/C)) := hb H _ hl hY U hW
        _ ≤ B * (T^u)^η * ((1+C)*T^(2*u-α)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (rpow_le_rpow (by linarith) hu' hη.le) hB) hx (by positivity) (by positivity)
        _ = B * (1+C) * (T^u)^η * T^(2*u-α) := by ring
        _ ≤ b := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
  refine (pack hP hb₀ hη (S T) (fun t h => (hh t h).1) hblock
    (fun t _ => A.h_one t)).trans_eq ?_
  unfold b
  rw [rpow_add hpT (2*u-α) ε,← hη',rpow_add hpT (u*η) (u*η),rpow_mul hpT.le u η]
  ring

theorem repeated_tail (hy : Dyadic A.h A.W) (hu : 0 < u) (ha : 0 < α)
    (hg : α ≤ 2*u)
    (hall : ∀ᶠ T : ℝ in atTop, ∀ t ∈ S T, A.h t ≤ T ^ u ∧ T ^ α < A.K t) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
      ((S T).card : ℝ) ≤ K * T^(2*u-α+ε) := by
  apply low_tail hy hu ha hg A.C_pos
  filter_upwards [hall] with T h t ht
  exact ⟨(h t ht).1,(h t ht).2.le.trans (A.K_le t)⟩

end BeyondBox.BranchFactors
