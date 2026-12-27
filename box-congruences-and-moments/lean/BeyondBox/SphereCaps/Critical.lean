module

public import BeyondBox.SphereCaps.Actual
public import BeyondBox.SphereCaps.Metric
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# The two-square obstruction at the critical radius
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.SphereCaps

def GoodPrimes (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, Nat.Prime p ∧ Nat.ModEq 4 p 1

/-- Jacobi's two-square formula in the squarefree case with all primes
congruent to one modulo four. Signs and order are counted. -/
def TwoSquares : Prop :=
  ∀ S : Finset ℕ, GoodPrimes S → ∃ T : Finset (ℤ × ℤ),
    T.card = 4 * 2 ^ S.card ∧ ∀ w : ℤ × ℤ,
      w ∈ T ↔ w.1^2 + w.2^2 = ((∏ p ∈ S, p : ℕ) : ℤ)

def pole (R : ℝ) : Vec ℝ := ![0,0,R]

def liftPair (M : ℕ) (w : ℤ × ℤ) : Vec ℤ := ![w.1,w.2,(M : ℤ)]

theorem pole_distance {M R : ℝ} (hM : 0 < M) (hR : 0 < R) (he : R^2 = M^2+M) :
    (R-M)^2 < R-M := by
  have hl : M < R := by nlinarith
  have hu : R < M+1 := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu)]

theorem pole_mem {M : ℕ} {w : ℤ × ℤ} {R : ℝ} (hM : 0 < M)
    (hR : 0 < R) (he : R^2 = (M : ℝ)^2 + M) (hw : w.1^2+w.2^2 = (M : ℤ)) :
    liftPair M w ∈ cap Form.round 0 R (pole R) (√R) := by
  have h : (w.1 : ℝ)^2 + (w.2 : ℝ)^2 = M := by exact_mod_cast hw
  constructor
  · simp [offset,liftPair,Fin.sum_univ_three]
    linarith only [he,h]
  have hd := pole_distance (Nat.cast_pos.mpr hM) hR he
  rw [sub_sq_comm R (M : ℝ)] at hd
  simp [Ball,liftPair,pole,Fin.sum_univ_three,sq_sqrt hR.le]
  linarith only [h,hd]

/-- Every product of distinct primes of the indicated type gives at least
four times two to the power of their number in one critical cap. -/
theorem critical_prime_product (input : TwoSquares) (S : Finset ℕ) (hS : GoodPrimes S) :
    let M := ∏ p ∈ S, p
    let R := √((M : ℝ)^2+M)
    0 < R ∧ Form.round.q (pole R) = R^2 ∧
      4 * 2 ^ S.card ≤ (cap Form.round 0 R (pole R) (√R)).ncard := by
  obtain ⟨T,ht,h⟩ := input S hS
  let M := ∏ p ∈ S, p
  let R := √((M : ℝ)^2+M)
  have hm : 0 < M := prod_pos fun p hp => (hS p hp).1.pos
  have hr : 0 < R := by unfold R; positivity
  have he : R^2 = (M : ℝ)^2 + M := sq_sqrt (by positivity)
  have hi : Function.Injective (liftPair M) := by
    intro x y h
    exact Prod.ext (congrFun h 0) (congrFun h 1)
  refine ⟨hr,by simp [pole,Fin.sum_univ_three],?_⟩
  have hf := cap_finite Form.round 0 R (pole R) (√R) (sqrt_nonneg _)
  rw [Set.ncard_eq_toFinset_card _ hf,← ht,← card_image_of_injective T hi]
  refine card_le_card ?_
  intro x hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
  exact hf.mem_toFinset.mpr (pole_mem hm hr he ((h w).mp hw))

theorem critical_unbounded (input : TwoSquares) (B : ℕ) :
    ∃ R : ℝ, 0 < R ∧ Form.round.q (pole R) = R^2 ∧
      B < (cap Form.round 0 R (pole R) (√R)).ncard := by
  obtain ⟨S,hS,hs⟩ :=
    (Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by decide)).exists_subset_card_eq B
  obtain ⟨hr,he,hc⟩ := critical_prime_product input S (fun _ hp => hS hp)
  rw [hs] at hc
  exact ⟨_,hr,he,(Nat.lt_two_pow_self).trans_le
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans hc)⟩

end BeyondBox.SphereCaps
