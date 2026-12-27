module

public import BeyondBox.CubicWeights.Assemble

/-!
# The compact weight input for the 1/8 short-coordinate saving
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicWeights

open Filter CubicFourier SquareSieve

/-- A single pair of constants works for all primes, moduli and residue classes. -/
theorem boxes {hard : Bool} {κ l r : ℝ} (hg : Geometry hard) (hr : 0 < r) (hr' : r ≤ 1)
    (hk : 5 / 4 < κ) (hk' : κ < 25 / 16) (hl : 0 < l) (hl' : l < 1 / 100)
    (hh : hard = true → 3 / 2 < κ) :
    ∃ M : ℝ, ∃ d : ℕ, 0 < M ∧ ∀ᶠ H : ℝ in atTop, ∀ p q t : ℕ,
    ∀ hp : BoxPrime H (7 / 16) p, ∀ hq : BoxPrime H (3 / 8) q,
    ∀ ht : BoxPrime H (κ - 13 / 16) t, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ H ^ l →
    m.Coprime (p*q*t) → ∀ a : Triple, ∃ R : Rectangle (W r) H m a,
      Nonempty (@BoxModel _ _ _ _ R p q t ⟨hp.1⟩ ⟨hq.1⟩ ⟨ht.1⟩ hard M (r^3) d) := by
  obtain ⟨D,d,hg⟩ := hg
  obtain ⟨P,hP⟩ := eventually_atTop.1 hg
  obtain ⟨M,hDM,hM⟩ := adequate r D
  have hm : 0 < M := by linarith [hM.size]
  refine ⟨M,d,hm,?_⟩
  have h₁ : ∀ᶠ H : ℝ in atTop, 4 ≤ H ^ (1 / 16 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).eventually_ge_atTop 4
  have h₂ : ∀ᶠ H : ℝ in atTop, max 5 (P : ℝ) ≤ low H :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).eventually_ge_atTop _
  filter_upwards [h₁,h₂, eventually_ge_atTop (1 : ℝ),SquareSieve.separated hk] with H h4 h5 hH he
  intro p q t hp hq ht m hpos hsmall hcop a
  let _ : Fact p.Prime := ⟨hp.1⟩
  let _ : Fact q.Prime := ⟨hq.1⟩
  let _ : Fact t.Prime := ⟨ht.1⟩
  have B := prime_data hH (le_trans (le_max_left _ _) h5) hk hk' he hp hq ht hcop
  have hreg : Regime H M l m := ⟨hH,h4,hm.le,hpos,hsmall,hl,hl'⟩
  have below {n : ℕ} (hn : Grid.InBand H n) : P ≤ n := by
    exact_mod_cast (le_max_right _ _).trans (h5.trans hn.2.1)
  have hp' := hP p (below B.first) hp.1 hp.2.1
  have hq' := hP q (below B.second) hq.1 hq.2.1
  have ht' := hP t (below B.third) ht.1 ht.2.1
  exact assemble hr hr' hM hreg B (fun e => square_width hreg (hh e) ht.2.2.1) a
    (rows_mono hp'.1 hDM) (rows_mono hq'.1 hDM) (rows_mono ht'.1 hDM) ht'.2

end BeyondBox.CubicWeights
