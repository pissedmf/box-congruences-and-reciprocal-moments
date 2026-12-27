module

public import BeyondBox.SiftTuples.Affine
public import BeyondBox.SiftTuples.Signs

/-!
# Joint sieve for a prescribed vector of valuations and a prescribed sign
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

/-- Number of atoms with the indicated exact valuations and sign. -/
def atom (a b : ℕ) (P : Finset ℕ) (e : ℕ → ℕ) (σ : Bool) : ℝ :=
  ((Ioc a b).filter fun n : ℕ => Lio n = bit σ ∧ ∀ p ∈ P, n.factorization p = e p).card

/-- Where a scalar summatory estimate on every large interval endpoint is needed. -/
def quotientRange (P : Finset ℕ) (a D t j : ℕ) : Prop :=
  ∀ T ∈ P.powerset, T.card ≤ j → t * (D * ∏ p ∈ T, p) ≤ a

theorem quotientRange_of_max {P : Finset ℕ} {a D t j Y : ℕ}
    (hY : ∀ p ∈ P, p ≤ Y) (hY₀ : 1 ≤ Y) (h : t * (D * Y ^ j) ≤ a) :
    quotientRange P a D t j := by
  intro T hT hj
  have hu : (∏ p ∈ T, p) ≤ Y ^ j := by
    refine le_trans ?_ (Nat.pow_le_pow_right hY₀ hj)
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p hp => hY p (mem_powerset.mp hT hp))
  exact (Nat.mul_le_mul_left t (Nat.mul_le_mul_left D hu)).trans h

def atomError (P : Finset ℕ) (a b D j : ℕ) (δ : ℝ) : ℝ :=
  D * (1 + (P.card : ℝ)) ^ j + δ * b * (∏ p ∈ P, (1 + 1 / (p : ℝ))) +
    (b - (a : ℝ)) / 2 * ((∑ p ∈ P, 1 / (p : ℝ)) ^ j / j.factorial)

private theorem event_eq (a b : ℕ) {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (e : ℕ → ℕ) (σ : Bool) :
    atom a b P e σ =
      (((Ioc a b).filter fun n => Lio n = bit σ ∧ part P e ∣ n).filter
        fun n => ∀ p ∈ P, ¬part P e * p ∣ n).card := by
  unfold atom
  congr 2
  ext n
  simp only [mem_filter]
  by_cases hn : n ∈ Ioc a b
  · have hx : n ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1).ne'
    simp only [valuations_iff hp hx, and_assoc]
  · simp [hn]

private theorem joint_intersection {a b d t : ℕ} {δ : ℝ} (σ : Bool)
    (hab : a ≤ b) (hd : 0 < d) (hδ : 0 ≤ δ) (hl : LiouvilleInput t δ)
    (T : Finset ℕ) (hp : ∀ p ∈ T, Nat.Prime p)
    (ht : t * (d * ∏ p ∈ T, p) ≤ a) :
    |((((Ioc a b).filter fun n => Lio n = bit σ ∧ d ∣ n).filter
        fun n => ∀ p ∈ T, d * p ∣ n).card : ℝ) -
      ((b - (a : ℝ)) / d / 2) * ∏ p ∈ T, 1 / (p : ℝ)| ≤
      1 + (δ * b / d) * ∏ p ∈ T, 1 / (p : ℝ) := by
  have he : (((Ioc a b).filter fun n => Lio n = bit σ ∧ d ∣ n).filter
        fun n => ∀ p ∈ T, d * p ∣ n) =
      ((Ioc a b).filter fun n => Lio n = bit σ ∧ d * (∏ p ∈ T, p) ∣ n) := by
    ext n
    simp only [mem_filter]
    by_cases hn : n ∈ Ioc a b
    · have hx : n ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1).ne'
      rw [and_assoc, and_assoc, extra_iff hp hx hd.ne']
    · simp [hn]
  have hm := Nat.mul_pos hd (prod_pos (s := T) (f := id) fun p h => (hp p h).pos)
  have h := sign_interval_error hab hm ((Nat.le_div_iff_mul_le hm).mpr ht) hδ hl σ
  change |(((Ioc a b).filter fun n => Lio n = bit σ ∧ d * (∏ p ∈ T, p) ∣ n).card : ℝ) -
      (b - (a : ℝ)) / ↑(d * ∏ p ∈ T, p) / 2| ≤ 1 + δ * (b / (↑(d * ∏ p ∈ T, p) : ℝ)) at h
  rw [Nat.cast_mul, Nat.cast_prod] at h
  rw [he, prod_div_distrib, prod_const_one]
  convert h using 2 <;> ring

/-- All smooth atoms through `D`, with no dependence on the number of possible
exponent vectors in the error. Both signs are obtained by one positive sieve. -/
theorem atom_bound {P : Finset ℕ} {a b D t j : ℕ} {δ : ℝ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hab : a ≤ b) (hδ : 0 ≤ δ)
    (hl : LiouvilleInput t δ) (ht : quotientRange P a D t j)
    (e : ℕ → ℕ) (σ : Bool) (hd : part P e ≤ D) :
    |atom a b P e σ - ((b - (a : ℝ)) / part P e / 2) * density P| ≤
      atomError P a b D j δ / part P e := by
  let d := part P e
  have hd₀ := part_pos hp e
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd₀
  have hρ : ∀ p ∈ P, 1 / (p : ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    intro p h
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (hp p h).one_lt.le) |>.trans_eq (one_div_one)⟩
  have hH : 0 ≤ (b - (a : ℝ)) / d / 2 := by
    have hx : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact div_nonneg (div_nonneg (sub_nonneg.mpr hx) hdr.le) (by norm_num)
  rw [event_eq a b hp e σ]
  have hs := brun ((Ioc a b).filter fun n => Lio n = bit σ ∧ d ∣ n) P
    (fun p n => d * p ∣ n) (fun p => 1 / (p : ℝ)) _ j hρ hH
  refine le_trans ?_ (hs.trans ?_)
  · unfold density d
    exact le_of_eq (by congr 9)
  let K := P.powerset.filter fun T => T.card ≤ j
  have hs₁ : (∑ _T ∈ K, (1:ℝ)) ≤ D * (1 + (P.card : ℝ)) ^ j / d := by
    have h := truncation_cost P (by norm_num : (0:ℝ) ≤ 1) j
    simp only [one_pow, one_mul] at h
    refine h.trans ?_
    rw [le_div_iff₀ hdr, mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
  have hs₂ : (∑ T ∈ K, ∏ p ∈ T, 1 / (p : ℝ)) ≤ ∏ p ∈ P, (1 + 1 / (p : ℝ)) := by
    rw [prod_one_add]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
      prod_nonneg fun _ _ => by positivity
  refine le_trans (add_le_add (sum_le_sum (g := fun T : Finset ℕ =>
    1 + (δ * b / d) * ∏ p ∈ T, 1 / (p : ℝ)) ?_) le_rfl) ?_
  · intro T hT
    refine le_trans ?_ (joint_intersection σ hab hd₀ hδ hl T
      (fun p h => hp p (mem_powerset.mp (mem_filter.mp hT).1 h))
      ((Nat.mul_le_mul_left t (Nat.mul_le_mul_right _ hd)).trans
        (ht T (mem_filter.mp hT).1 (mem_filter.mp hT).2)))
    exact le_of_eq (by unfold d; congr 9)
  rw [sum_add_distrib, ← mul_sum]
  have hn := mul_le_mul_of_nonneg_left hs₂ (by positivity : 0 ≤ δ * b / d)
  refine (add_le_add (add_le_add hs₁ hn) le_rfl).trans_eq ?_
  unfold atomError d
  ring

end BeyondBox.SiftTuples
