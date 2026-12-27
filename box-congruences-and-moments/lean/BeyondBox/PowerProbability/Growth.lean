module

public import BeyondBox.PowerProbability.Single
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Passing from sparse height stages to arbitrary power growth
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.UniformLittlewood
open scoped Classical

namespace BeyondBox.PowerProbability

private theorem tail_sparse {Q : ℕ → ℝ} {R : ℝ} (hR : 1 < R)
    (h : ∀ᶠ n in atTop, 1 ≤ Q n ∧ R * (Q n)^2 ≤ Q (n+1)) :
    ∃ Y : Set ℝ, sparse Y R ∧ ∀ᶠ j in atTop, Q j ∈ Y := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hstep {k : ℕ} (hk : N ≤ k) : Q k ≤ Q (k+1) := by
    obtain ⟨h₁, h₂⟩ := hN k hk
    exact (le_self_pow₀ h₁ (by decide : (2:ℕ) ≠ 0)).trans
      ((le_mul_of_one_le_left (sq_nonneg _) hR.le).trans h₂)
  have hmono {i j : ℕ} (hi : N ≤ i) (hij : i ≤ j) : Q i ≤ Q j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact ih.trans (hstep (hi.trans hj))
  refine ⟨Q '' Set.Ici N, ?_, (eventually_ge_atTop N).mono fun j hj => ⟨j, hj, rfl⟩⟩
  rintro _ ⟨i, hi, rfl⟩
  refine ⟨(hN i hi).1, ?_⟩
  rintro _ ⟨j, hj, rfl⟩ hij
  have hlt : i < j := lt_of_not_ge fun hji => hij.not_ge (hmono hj hji)
  exact (hN i hi).2.trans (hmono (le_trans hi (Nat.le_succ _)) hlt)

private theorem residue_tendsto {h : ℕ} (hh : 0 < h) (r : ℕ) :
    Tendsto (fun k : ℕ => h * k + r) atTop atTop := by
  refine tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun k hk => ?_
  exact hk.trans ((Nat.le_mul_of_pos_left _ hh).trans (Nat.le_add_right _ _))

private theorem iterate_growth {Q : ℕ → ℝ} {a : ℝ} (ha : 1 < a) {j : ℕ}
    (hQ : 1 ≤ Q j) (h : ∀ n ≥ j, Q n ^ a ≤ Q (n+1)) (k : ℕ) :
    Q j ^ (a ^ k) ≤ Q (j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Real.rpow_mul (by linarith : 0 ≤ Q j)]
    exact (Real.rpow_le_rpow (by positivity) ih (by linarith)).trans
      (h _ (Nat.le_add_right j k))

private theorem residue_wins {Q : ℕ → ℝ} {a : ℝ} (ha : 1 < a)
    (ht : Tendsto Q atTop atTop) (hs : ∀ᶠ n in atTop, Q n ^ a ≤ Q (n+1))
    {h p : ℕ} (hp : 0 < p) (hh : 0 < h) (ha' : 3 < a ^ h) (r : ℕ) :
    Guards (eventuallyPositive p (fun k => Q (h*k+r))) := by
  have ht' := residue_tendsto hh r
  apply guard_sparse hp (ht.comp ht')
  intro R hR
  apply tail_sparse hR
  obtain ⟨N, hn⟩ := eventually_atTop.mp hs
  filter_upwards [ht'.eventually (eventually_ge_atTop N),
    (ht.comp ht').eventually (eventually_ge_atTop R)] with k hk hk'
  let j := h*k+r
  change N ≤ j at hk
  change R ≤ Q j at hk'
  have hQ := hR.le.trans hk'
  have h₃ : R * Q j ^ 2 ≤ Q j ^ (3 : ℕ) := by
    rw [show (3:ℕ) = 2 + 1 by rfl, pow_succ' (Q j) 2]
    exact mul_le_mul_of_nonneg_right hk' (sq_nonneg _)
  refine ⟨hQ, h₃.trans ?_⟩
  have hiter := iterate_growth ha hQ (fun n hn' => hn n (hk.trans hn')) h
  change Q j ^ (3:ℕ) ≤ Q (h * (k+1) + r)
  rw [show h * (k+1) + r = j + h by unfold j; ring]
  refine le_trans ?_ hiter
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hQ (by simpa using ha'.le)

theorem winning_power {Q : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (ht : Tendsto Q atTop atTop) (hs : ∀ᶠ n in atTop, Q n ^ (1+ε) ≤ Q (n+1))
    {p : ℕ} (hp : 0 < p) :
    AbsoluteWinning (eventuallyPositive p Q) := by
  have ha : 1 < 1 + ε := by linarith
  obtain ⟨h, hh⟩ := pow_unbounded_of_one_lt 3 ha
  have hh' : 0 < h := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, pow_zero] at hh
    norm_num at hh
  let E := fun r : Fin h => eventuallyPositive p (fun k => Q (h*k+r.val))
  refine winning_mono ?_ (interleave hh' E (fun r => residue_wins ha ht hs hp hh' hh r.val))
  intro x hx
  have hpos (r : Fin h) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
      δ ≤ U {p} (Q (h*k+r.val)) x 0 := Set.mem_iInter.mp hx r
  choose δ hδ hU using hpos
  have hi : (univ : Finset (Fin h)).Nonempty := ⟨⟨0, hh'⟩, mem_univ _⟩
  obtain ⟨r, _, hr⟩ := exists_min_image univ δ hi
  refine ⟨δ r, hδ r, ?_⟩
  have hall : ∀ᶠ k in atTop, ∀ i : Fin h, δ i ≤ U {p} (Q (h*k+i.val)) x 0 :=
    eventually_all.mpr hU
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  filter_upwards [eventually_ge_atTop (h*N)] with j hj
  let i : Fin h := ⟨j%h, Nat.mod_lt j hh'⟩
  have hu := hN (j/h) ((Nat.le_div_iff_mul_le hh').mpr (by simpa [Nat.mul_comm] using hj)) i
  rw [show h*(j/h)+i.val = j by rw [add_comm]; exact Nat.mod_add_div _ _] at hu
  exact (hr i (mem_univ _)).trans hu

end BeyondBox.PowerProbability
