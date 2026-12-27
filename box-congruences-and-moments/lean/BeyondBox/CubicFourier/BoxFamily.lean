module

public import BeyondBox.CubicFourier.BoxModel
public import BeyondBox.CubicFourier.Sieve

/-!
# The uniform count with data on the original weights and the two geometric covers
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open Filter SquareSieve

theorem prime_data {H κ : ℝ} {p q r m : ℕ} (hH : 1 ≤ H) (hs : 5 ≤ low H)
    (hk : 5 / 4 < κ) (hk' : κ < 25 / 16) (he : SquareSieve.Separated H κ)
    (hp : BoxPrime H (7 / 16) p) (hq : BoxPrime H (3 / 8) q)
    (hr : BoxPrime H (κ - 13 / 16) r) (hm : m.Coprime (p*q*r)) :
    PrimeData H m p q r := by
  obtain ⟨h₁,h₂⟩ := he.order hp hq hr
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right] at hm
  exact ⟨in_band hH hs (by norm_num) (by norm_num) hp,
    in_band hH hs (by norm_num) (by norm_num) hq,
    in_band hH hs (by linarith) (by linarith) hr, hp.2.2.2,hq.2.2.2,
    (Nat.coprime_primes hp.1 hq.1).mpr h₁.ne',
    (Nat.coprime_primes hp.1 hr.1).mpr h₂.ne,
    (Nat.coprime_primes hq.1 hr.1).mpr (h₁.trans h₂).ne,
    hm.1.1.symm,hm.1.2.symm,hm.2.symm⟩

structure BoxFamily (hard : Bool) (S : Samples) (w : Weight) (κ l c : ℝ) : Prop where
  lower : 5 / 4 < κ
  upper : κ < 25 / 16
  positive : 0 < l
  small : l < 1 / 100
  square : hard = true → 3 / 2 < κ ∧ 5 * l < 25 / 8 - 2 * κ
  period : hard = false → 2 * l ≤ 3 - 2 * κ
  samples : ∀ᶠ H : ℝ in atTop, ∀ Q, Qrange H κ Q → Matches S w H Q
  boxes : ∃ M : ℝ, ∃ d : ℕ, 0 < M ∧ ∀ᶠ H : ℝ in atTop, ∀ p q r : ℕ,
    ∀ hp : BoxPrime H (7 / 16) p, ∀ hq : BoxPrime H (3 / 8) q,
    ∀ hr : BoxPrime H (κ - 13 / 16) r, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ H ^ l →
    m.Coprime (p*q*r) → ∀ a : Triple, ∃ R : Rectangle w H m a,
      Nonempty (@BoxModel _ _ _ _ R p q r ⟨hp.1⟩ ⟨hq.1⟩ ⟨hr.1⟩ hard M c d)

variable {S : Samples} {w : Weight} {κ l c : ℝ} {hard : Bool}

theorem BoxFamily.family (B : BoxFamily hard S w κ l c) : Family hard S w κ l c := by
  obtain ⟨M,d,hM,h⟩ := B.boxes
  refine ⟨B.lower,B.upper,B.positive,B.small,B.square,B.period,M,d,hM,?_⟩
  have ht : ∀ᶠ H : ℝ in atTop, 4 ≤ H ^ (1 / 16 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).eventually_ge_atTop 4
  have hs : ∀ᶠ H : ℝ in atTop, 5 ≤ low H :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).eventually_ge_atTop 5
  filter_upwards [eventually_ge_atTop (1 : ℝ), SquareSieve.separated B.lower,
    h,B.samples,ht,hs] with H hH he hmodels hmatch h4 h5
  intro p q r hp hq hr m hm hm' hcop z
  let _ : Fact p.Prime := ⟨hp.1⟩
  let _ : Fact q.Prime := ⟨hq.1⟩
  let _ : Fact r.Prime := ⟨hr.1⟩
  let _ : NeZero m := ⟨hm.ne'⟩
  let a : Triple := (z.1.val,z.2.1.val,z.2.2.val)
  have ha : residue m a = z := by simp [residue, a]
  obtain ⟨R,⟨model⟩⟩ := hmodels p q r hp hq hr m hm hm' hcop a
  have hreg : Regime H M l m := ⟨hH,h4,hM.le,hm,hm',B.positive,B.small⟩
  have hd := prime_data hH h5 B.lower B.upper he hp hq hr hcop
  have hw := hmatch (p*q*r) ⟨p,q,r,hp,hq,hr,rfl⟩
  rw [← ha]
  exact ⟨model.model hreg hd hw⟩

theorem BoxFamily.estimate (B : BoxFamily hard S w κ l c) : ClassEstimate S w κ l c :=
  B.family.estimate

end BeyondBox.CubicFourier
