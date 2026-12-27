module

public import BeyondBox.RadicalBound.Source

/-!
# The exceptional-height comparison and prime scale on one shell
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open Real

variable {A : Type*} {H : A → ℝ} {F : A → ℕ} {n j s : ℕ}

/-- The height inequality on the double blowup before a prime is chosen.
The polynomial and the error are uniform in the shell and threshold. -/
theorem Diagonal.shell (D : Diagonal H F n j s) (hs : 3 ≤ s)
    (g : Growth H F n) (hv : D.Y.inequality) {γ : ℝ} (hγ : 0 < γ) :
    ∃ P : MvPolynomial (Fin s) ℚ, P ≠ 0 ∧ ∃ B : ℝ,
      ∀ R Y : ℝ, 2 ≤ R → 1 ≤ Y → ∀ t : Fin s → A,
      (∀ i, R ≤ H (t i) ∧ H (t i) < 2 * R ∧ Y ≤ weight H F n (t i)) →
      MvPolynomial.eval ((Pair.slope ∘ D.rep) ∘ t) P ≠ 0 →
      ∃ z : D.Ω, D.x z = t ∧ ((s : ℝ) - 2) * D.metric.effective.height z ≤
        s * ((j : ℝ) * log R - log Y) + s * γ * log R + B := by
  obtain ⟨η, hη, hη'⟩ := exists_rat_btwn (div_pos hγ D.positive)
  obtain ⟨Z, hz, hp, C, hc⟩ := hv η (by exact_mod_cast hη)
  obtain ⟨P, hP, hlift⟩ := D.lift Z hz hp
  refine ⟨P, hP, C + (1 + (η : ℝ)) * D.cost + s * ((j : ℝ) + γ) * log 2, ?_⟩
  intro R Y hR hY t ht hP'
  obtain ⟨z, rfl, hZ⟩ := hlift t hP'
  refine ⟨z, rfl, ?_⟩
  have hr := zero_lt_two.trans_le hR
  have hy := zero_lt_one.trans_le hY
  have hbound : ∀ i ∈ (univ : Finset (Fin s)),
      score H F n j (D.x z i) + γ * log (H (D.x z i)) ≤
        ((j : ℝ) + γ) * (log 2 + log R) - log Y := by
    intro i _
    have hw := log_le_log hy (ht i).2.2
    rw [g.log_weight (j := j)] at hw
    have hh := log_le_log (g.height_pos _) (ht i).2.1.le
    rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) hr.ne'] at hh
    linarith only [hw, mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (j : ℝ) + γ)]
  have hsum := sum_le_sum hbound
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hK := D.canonical z
  rw [discrepancy_eq hs] at hK
  have hN := count_le_sum D.Y (D.point z) (fun i => F (D.x z i)) (D.contacts z)
  have ha := mul_le_mul_of_nonneg_left (D.ample z) hη.le
  have hu := mul_le_mul_of_nonneg_right ((lt_div_iff₀ D.positive).mp hη').le
    (show 0 ≤ ∑ i, log (H (D.x z i)) from sum_nonneg fun _ _ => g.log_nonneg _)
  unfold score at hsum
  rw [sum_sub_distrib, ← mul_sum] at hsum
  linarith only [hsum, hK, hN, ha, hu, hc (D.point z) hZ]

/-- A good prime at the scale in the synthesis. Both implicit constants
are independent of the threshold and all heights in the shell. -/
theorem Growth.shell_prime (g : Growth H F n) (j N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R Y : ℝ, 2 ≤ R → 1 ≤ Y → ∀ S : Finset A,
      (∀ x ∈ S, H x < 2 * R) →
      ∃ p : ℕ, p.Prime ∧ N < p ∧
        R ^ (ε / 2) * max 1 (R ^ j / Y) < p ∧
        (p : ℝ) ≤ C * (R ^ (ε / 2) * max 1 (R ^ j / Y)) ∧
        S.card ≤ 2 * (S.filter fun x => ¬ p ∣ F x).card := by
  let K := max g.cost (log ((N : ℝ) + 1)) + 1
  have hK : g.cost < K := (le_max_left _ _).trans_lt (lt_add_one _)
  have hk : log ((N : ℝ) + 1) < K := (le_max_right _ _).trans_lt (lt_add_one _)
  have h₀ := g.nonneg.trans_lt hK
  have he' : 0 < ε / 2 := by positivity
  obtain ⟨C, hC, h⟩ := g.half he' hK
  refine ⟨C * 2 ^ (ε / 2), by positivity, fun R Y hR _ S hs => ?_⟩
  let M := max 1 (R ^ j / Y)
  have hm : 1 ≤ M := le_max_left _ _
  have hm' := zero_lt_one.trans_le hm
  have hr := zero_lt_two.trans_le hR
  have h₂ : 1 ≤ 2 * R := by linarith
  have hL := Real.log_nonneg h₂
  have hM := Real.log_nonneg hm
  obtain ⟨p, hp, hlo, hhi, hcard⟩ := h (log (2 * R)) (log M) hL hM S
    (fun x hx => log_le_log (g.height_pos x) (hs x hx).le)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hn : N < p := by
    have hl : log ((N : ℝ) + 1) < log p :=
      hk.trans ((le_add_of_nonneg_right (by positivity)).trans_lt hlo)
    have ht := (log_lt_log_iff (by positivity : 0 < (N : ℝ) + 1) hp').mp hl
    exact_mod_cast ((lt_add_one (N : ℝ)).trans ht)
  have hw : exp (log M + ε / 2 * log (2 * R)) =
      2 ^ (ε / 2) * (R ^ (ε / 2) * M) := by
    rw [exp_add, exp_log hm', mul_comm (ε / 2), ← rpow_def_of_pos (by positivity),
      mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
    ring
  have hl : exp (log M + ε / 2 * log (2 * R)) < p := by
    rw [← exp_log hp', exp_lt_exp]
    exact lt_trans (lt_add_of_pos_left _ h₀) hlo
  rw [hw] at hl hhi
  refine ⟨p, hp, hn, ?_, ?_, hcard⟩
  · exact (le_mul_of_one_le_left (by positivity)
      (one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) he'.le)).trans_lt hl
  · rw [mul_assoc]
    exact (le_add_of_nonneg_right zero_le_one).trans hhi

end BeyondBox.RadicalBound
