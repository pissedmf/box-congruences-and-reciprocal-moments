module

public import BeyondBox.TwistExtended.Basic
public import BeyondBox.TwistMinimum.Basic

/-!
# Root sections with the first-minimum discrepancy
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Classical

namespace BeyondBox.TwistExtended

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open BeyondBox.TwistCensus.Branch BeyondBox.TwistEuler


def Sharp (A B : ℤ) (η X : ℝ) : Prop :=
  ∀ (u : ℕ) (r : Root), IsRoot A B u r → (u:ℝ) ≤ X → ∀ U : ℝ, 0 < U → U ≤ X →
    ∀ S : Finset Vec, (∀ v, v ∈ S ↔ RealBox A B η U v ∧ Span u r v) →
      |(S.card:ℝ) - U^2 * volume.real (realWindow (realQ A B) η) / (u:ℝ)^2 *
        primFactor u| ≤ X^(lossExp η) * (1+U/TwistLong.lam u r)

def cutoff (η X : ℝ) := ⌊X^(truncExp true η)⌋₊

variable {A B : ℤ} (hd : 4*A^3+27*B^2 ≠ 0)
  (F : Dedekind (colors hd).r (colors hd).bad)
  {α η X C E : ℝ} (G₀ : CensusData ((colors hd).labels hd F) α η X C E)
  (hη : 0 < η) (hm : Margins true α η X (X^(lossExp η))) (hP : Sharp A B η X)

include hη hm in
theorem small {q} (hq : q ∈ ((colors hd).model hd F).core (J A B) (4*α) η X)
    {k : ℕ} (hk : k ∈ Icc 1 (cutoff η X)) :
    ((m q*k:ℕ):ℝ) ≤ Real.sqrt X := by
  have hx := zero_lt_one.trans hm.xpos
  have hk' : (k:ℝ) ≤ X^(truncExp true η) :=
    (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans hm.index
  rw [Nat.cast_mul,mul_comm]
  have hkk := mul_le_mul hk' (((colors hd).model hd F).modulus_le hm.xpos hη hq)
    (Nat.cast_nonneg _) (by positivity)
  have h1 := le_mul_of_one_le_left (by positivity : 0 ≤ X^(truncExp true η))
    (show 1 ≤ (X^(lossExp η))^20 from one_le_pow₀ hm.budget)
  exact hkk.trans ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans hm.moduli)

include hη hm hP in
theorem single {q} (hq : q ∈ ((colors hd).model hd F).core (J A B) (4*α) η X)
    {k : ℕ} (hk : k ∈ Icc 1 (cutoff η X)) {r : Root} (hr : r ∈ (colors hd).lift q k) :
    |(((colors hd).sectionSet q η (((colors hd).model hd F).dilation X q) k r).card:ℝ) -
      Real.sqrt X * volume.real (realWindow (realQ A B) η) * rootCore z (m q) k| ≤
      X^(lossExp η) * (1 + ((colors hd).model hd F).dilation X q / TwistLong.lam (m q*k) r) := by
  let T := (colors hd).model hd F
  have hx := zero_lt_one.trans hm.xpos
  have hr' := (small hd F hη hm hq hk).trans (Real.sqrt_le_self_iff.mpr (Or.inr hm.xpos.le))
  have hU : T.dilation X q ≤ X := by
    refine (T.U_le hm.xpos hη hq).trans ?_
    exact (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hm.budget)).trans
      (hm.windows.trans (Real.sqrt_le_self_iff.mpr (Or.inr hm.xpos.le)))
  have hp := hP _ _ ((colors hd).lift_spec hr) hr' (T.dilation X q) (T.dilation_pos hx q) hU _
    ((colors hd).section_mem q η (T.dilation X q) hr)
  rw [(colors hd).normalized_mass hd F hm.xpos] at hp
  exact hp

set_option maxHeartbeats 700000 in
def rows (hη : 0 < η) (hm : Margins true α η X (X^(lossExp η)))
    (hP : Sharp A B η X) :
    Rows G₀.census Root (volume.real (realWindow (realQ A B) η)) z (cutoff η X) where
  row := fun q => (colors hd).row q η (((colors hd).model hd F).dilation X q) (cutoff η X)
  table := fun q => (colors hd).table q η (((colors hd).model hd F).dilation X q) (cutoff η X)
  err := fun y => X^(lossExp η) * (1 + ((colors hd).model hd F).dilation X y.1 / lam hd y)
  census := fun _ hq => (colors hd).window_match hd F G₀ (cutoff η X) hq
  bound := fun _ _ => le_max_left _ _
  density := fun q _ => (colors hd).exact_density q hd
  lattice := by
    intro q hq k hk r hr
    have he := single hd F hη hm hP (q:=q) hq (k:=k) hk (r:=r) hr
    rw [← (colors hd).table_count _ _ _ (cutoff η X)] at he
    exact he

end BeyondBox.TwistExtended
