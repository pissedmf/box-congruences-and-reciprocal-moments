module

public import BeyondBox.WeightedDiagonal.Compare

/-!
# Sparse radicals and large prime-ideal squares
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open Filter MvPolynomial BoxMoments.Geometry OAI.NumberTheory.Vojta
variable {k : ℕ} {N : Point k → ℕ} {S : ℝ → Finset (Point k)} {δ c : ℝ}

/-- The exceptional tuples have small logarithmic radical. -/
def SmallRad (N : Point k → ℕ) (δ H : ℝ) (x : Point k) : Prop :=
  Real.log (rad (N x)) ≤ (9*k - δ) * Real.log H

/-- Little-oh with respect to the weighted volume. -/
def Sparse (k : ℕ) (T : ℝ → Finset (Point k)) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ H : ℝ in atTop, ((T H).card : ℝ) < c * H^(5*k)

/-- The compatibility with the upstream pair is part of each resolution.
Only one choice of the number of copies is used for each exponent loss. -/
theorem sparse_radicals (v : TruncatedHeightInequality)
    (hk : 1 ≤ k) (K D : ℕ)
    (hs : ∀ᶠ H : ℝ in atTop, ∀ x ∈ S H,
      InBox (weight k) K H x ∧ 0 < N x ∧ (N x : ℝ) ≤ H^D)
    (models : ∀ t : ℕ, 1 ≤ t → Nonempty (Resolution S N t))
    (hδ : 0 < δ) :
    Sparse k (fun H => (S H).filter (SmallRad N δ H)) := by
  intro c hc
  obtain ⟨t,ht,hgain⟩ := choose_copies k hδ
  obtain ⟨M⟩ := models t ht
  obtain ⟨η,he,he'⟩ := choose_error M.A
  obtain ⟨Z,hZ,hZ',C,hv⟩ := BoxMoments.Vojta.specialize v M.Y M.presentation η he
  obtain ⟨P,hP,hopen⟩ := M.lift Z hZ hZ'
  obtain ⟨L,hL,hcl⟩ := cluster (weight_sum k) (weight_pos k) K D M.P₀ hc hP N
  let U := C + (η : ℝ)*M.B + M.B + M.B + (5*k*(t : ℝ)-3)*Real.log L
  filter_upwards [hs,hcl,eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop U)] with H hS hcl' hH hlarge
  by_contra! h
  let E := (S H).filter (SmallRad N δ H)
  obtain ⟨p,hp,hp',hpH,x,hx,hm,ho⟩ := hcl' E h
    (fun x hx => hS _ (mem_filter.mp hx).1)
  have hx' (i) : x i ∈ S H := (mem_filter.mp (hx i).1).1
  obtain ⟨y,hy,⟨r⟩⟩ := hopen H hH x hx' ho
  have hu := log_upper r hH (fun i => (hS _ (hx' i)).2.1)
    (fun i => (mem_filter.mp (hx i).1).2) he he' (hv _ hy)
  have hl := log_lower hk ht hH hpH hL
    (local_lower (r.place p hp hp' (fun i => (hx i).2) hm) hm)
  have hg := mul_le_mul_of_nonneg_right hgain (Real.log_nonneg hH)
  change U < Real.log H at hlarge
  unfold U at hlarge
  linarith only [hu,hl,hg,hlarge]

end BeyondBox.WeightedDiagonal

namespace BeyondBox.WeightedDiagonal

open Filter OAI.NumberTheory.Vojta

/-- A square at a prime ideal of norm `p^f` loses at least that norm
even though a rational prime is counted only once. -/
theorem rad_mul_le {n p f : ℕ} (hn : 0 < n) (hp : p.Prime) (hf : 1 ≤ f)
    (h : (p^f)^2 ∣ n) : p^f * rad n ≤ n := by
  obtain ⟨m,rfl⟩ := h
  have hm : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne')
  have hpr : ((p^f)^2 * m).primeFactors = insert p m.primeFactors := by
    rw [Nat.primeFactors_mul (by have := hp.pos; positivity) hm.ne',
      ← pow_mul, Nat.primeFactors_prime_pow (by omega) hp, singleton_union]
  have hr : rad ((p^f)^2 * m) ≤ p * m := by
    have ha : rad m ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
    unfold rad
    rw [hpr]
    by_cases he : p ∈ m.primeFactors
    · rw [insert_eq_of_mem he]
      exact ha.trans (Nat.le_mul_of_pos_left m hp.pos)
    · rw [prod_insert he]
      exact Nat.mul_le_mul_left p ha
  calc
    _ ≤ p^f * (p * m) := Nat.mul_le_mul_left _ hr
    _ ≤ p^f * (p^f * m) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _))
    _ = _ := by ring

def LargeSquare (δ H : ℝ) (n : ℕ) : Prop :=
  ∃ p f : ℕ, p.Prime ∧ 1 ≤ f ∧ H^δ < (p : ℝ)^f ∧ (p^f)^2 ∣ n

theorem log_of_large_square {k n : ℕ} {H C δ : ℝ} (hH : 0 < H)
    (hn : 0 < n) (hN : (n : ℝ) ≤ C * H^(9*k)) (hC : C ≤ H^(δ/2))
    (h : LargeSquare δ H n) :
    Real.log (rad n) ≤ (9*k - δ/2) * Real.log H := by
  obtain ⟨p,f,hp,hf,hq,hm⟩ := h
  have hr : (p : ℝ)^f * rad n ≤ n := by exact_mod_cast rad_mul_le hn hp hf hm
  have hu : H^δ * rad n ≤ H^(δ/2) * H^(9*k) :=
    (mul_le_mul_of_nonneg_right hq.le (Nat.cast_nonneg _)).trans
      ((hr.trans hN).trans (mul_le_mul_of_nonneg_right hC (by positivity)))
  have hr' : 0 < (rad n : ℝ) := Nat.cast_pos.mpr (rad_pos n)
  have hlog := Real.log_le_log (by positivity) hu
  rw [Real.log_mul (by positivity) hr'.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hH, Real.log_rpow hH, Real.log_pow] at hlog
  push_cast at hlog
  linarith

variable {k : ℕ} {N : Point k → ℕ} {S : ℝ → Finset (Point k)} {δ C : ℝ}

theorem large_squares (v : TruncatedHeightInequality) (hk : 1 ≤ k) (K : ℕ)
    (hs : ∀ᶠ H : ℝ in atTop, ∀ x ∈ S H,
      InBox (weight k) K H x ∧ 0 < N x ∧ (N x : ℝ) ≤ C * H^(9*k))
    (models : ∀ t : ℕ, 1 ≤ t → Nonempty (Resolution S N t))
    (hδ : 0 < δ) :
    Sparse k (fun H => (S H).filter fun x => LargeSquare δ H (N x)) := by
  have hbound : ∀ᶠ H : ℝ in atTop, ∀ x ∈ S H,
      InBox (weight k) K H x ∧ 0 < N x ∧ (N x : ℝ) ≤ H^(9*k+1) := by
    filter_upwards [hs,eventually_ge_atTop C,eventually_ge_atTop (0 : ℝ)] with H hh hC hH x hx
    obtain ⟨hb,hn,hN⟩ := hh x hx
    rw [pow_succ']
    exact ⟨hb,hn,hN.trans (mul_le_mul_of_nonneg_right hC (by positivity))⟩
  have hp : 0 < δ/2 := by positivity
  intro c hc
  filter_upwards [hs,sparse_radicals v hk K (9*k+1) hbound models hp c hc,
    tendsto_rpow_atTop hp |>.eventually (eventually_ge_atTop C),
    eventually_gt_atTop (0 : ℝ)] with H hh hs' hC hH
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) hs'
  intro x hx
  obtain ⟨hi,hx⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hi, log_of_large_square hH (hh x hi).2.1 (hh x hi).2.2 hC hx⟩

end BeyondBox.WeightedDiagonal
