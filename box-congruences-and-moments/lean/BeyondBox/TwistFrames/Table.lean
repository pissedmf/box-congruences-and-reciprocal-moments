module

public import BeyondBox.TwistFrames.Model
public import BeyondBox.TwistPlanar.Main

/-!
# A concrete table with the pointwise counting discrepancy
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

def PlanarAt (A B : ℤ) (η X : ℝ) : Prop :=
  ∀ (u : ℕ) (r : Root), IsRoot A B u r → (u:ℝ) ≤ X → ∀ U : ℝ, 0 < U → U ≤ X →
    ∀ S : Finset Vec, (∀ v, v ∈ S ↔ RealBox A B η U v ∧ Span u r v) →
      |(S.card:ℝ) - U^2 * volume.real (realWindow (realQ A B) η) / (u:ℝ)^2 *
        primFactor u| ≤ X^(lossExp η) * (1+U)

theorem eventual_planar (A B : ℤ) {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∀ᶠ X in atTop, PlanarAt A B η X := TwistPlanar.planar A B η hη hη'

def K₀ (η X : ℝ) := ⌊X^(truncExp false η)⌋₊

open BeyondBox.TwistEuler

namespace Colors

variable {n : ℕ} {A B : ℤ} {J : Finset (Fin (n+1))} (D : Colors A B J)
  (hd : 4*A^3+27*B^2 ≠ 0) (F : Dedekind D.r D.bad)
  {α η X C E : ℝ} (G₀ : CensusData (D.labels hd F) α η X C E)
  (hη : 0 < η) (hm : Margins false α η X (X^(lossExp η))) (hP : PlanarAt A B η X)

private theorem filter_spec (s : Finset Vec) (f : Vec → Prop) (d e : DecidablePred f) :
    @Finset.filter Vec f d s = @Finset.filter Vec f e s := by rw [Subsingleton.elim d e]

theorem table_count (q : P n D.bad) (η U : ℝ) (K k : ℕ) (r : Root) :
    (D.table q η U K).count k r = ((D.sectionSet q η U k r).card:ℝ) := by
  unfold Roots.count sectionSet
  apply congrArg (fun s : Finset Vec => (s.card:ℝ))
  exact filter_spec _ _ _ _

include hη hm hP in
theorem single {q : P n D.bad} (hq : q ∈ (D.model hd F).core J (4*α) η X)
    {k : ℕ} (hk : k ∈ Icc 1 (K₀ η X)) {r : Root} (hr : r ∈ D.lift q k) :
    |((D.sectionSet q η ((D.model hd F).dilation X q) k r).card:ℝ) -
      Real.sqrt X * volume.real (realWindow (realQ A B) η) * rootCore z (m q) k| ≤
      X^(lossExp η) * (1 + (D.model hd F).dilation X q) := by
  let T := D.model hd F
  have hx := zero_lt_one.trans hm.xpos
  have hk' : (k:ℝ) ≤ X^(truncExp false η) :=
    (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans hm.index
  have hr' : ((m q*k:ℕ):ℝ) ≤ X := by
    rw [Nat.cast_mul,mul_comm]
    have hkk := (mul_le_mul hk' (T.modulus_le hm.xpos hη hq)
      (Nat.cast_nonneg _) (by positivity))
    have h1 := le_mul_of_one_le_left (by positivity : 0 ≤ X^(truncExp false η))
      (show 1 ≤ (X^(lossExp η))^20 from one_le_pow₀ hm.budget)
    exact hkk.trans ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans
      (hm.moduli.trans (Real.sqrt_le_self_iff.mpr (Or.inr hm.xpos.le))))
  have hU : T.dilation X q ≤ X := by
    refine (T.U_le hm.xpos hη hq).trans ?_
    exact (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hm.budget)).trans
      (hm.windows.trans (Real.sqrt_le_self_iff.mpr (Or.inr hm.xpos.le)))
  have hp := hP _ _ (D.lift_spec hr) hr' (T.dilation X q) (T.dilation_pos hx q) hU _
    (D.section_mem q η (T.dilation X q) hr)
  rw [D.normalized_mass hd F hm.xpos] at hp
  exact hp

set_option maxHeartbeats 700000 in
def rows (hη : 0 < η) (hm : Margins false α η X (X^(lossExp η)))
    (hP : PlanarAt A B η X) :
    Rows G₀.census Root (volume.real (realWindow (realQ A B) η)) z (K₀ η X) where
  row := fun q => D.row q η ((D.model hd F).dilation X q) (K₀ η X)
  table := fun q => D.table q η ((D.model hd F).dilation X q) (K₀ η X)
  err := fun y => X^(lossExp η) * (1 + (D.model hd F).dilation X y.1)
  census := fun _ hq => D.window_match hd F G₀ (K₀ η X) hq
  bound := fun _ _ => le_max_left _ _
  density := fun q _ => D.exact_density q hd
  lattice := by
    intro q hq k hk r hr
    have he := D.single hd F hη hm hP (q:=q) hq (k:=k) hk (r:=r) hr
    rw [← D.table_count _ _ _ (K₀ η X)] at he
    exact he

end Colors

end BeyondBox.TwistFrames
