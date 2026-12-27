module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases

/-!
# Small prime exclusions and weighted counting for the split cubic
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest

/-- A fixed congruence modulus taking care of all small primes at once. -/
structure SmallMod (W : ℕ) : Prop where
  pos : 0 < W
  absorbs : ∀ k : ℕ, 0 < k → k ≤ 1000 → k ^ 2 ∣ W

theorem exists_smallMod : ∃ W, SmallMod W := by
  refine ⟨(Nat.factorial 1000) ^ 2, pow_pos (Nat.factorial_pos _) _, ?_⟩
  exact fun k hk hk' => pow_dvd_pow_of_dvd (Nat.dvd_factorial hk hk') _

theorem SmallMod.dvd {W k : ℕ} (hW : SmallMod W) (hk : 0 < k) (hk' : k ≤ 1000) :
    k ∣ W :=
  dvd_trans (dvd_pow_self k (by decide : 2 ≠ 0)) (hW.absorbs k hk hk')

/-- Weight of an integer under harmonic sampling. -/
def wt (k : ℕ) : ℝ := 1 / k

lemma wt_nonneg (k : ℕ) : 0 ≤ wt k := by unfold wt; positivity

lemma wt_mul (k l : ℕ) : wt (k*l) = wt k * wt l := by
  simp [wt, mul_comm]

/-- A finite uniform version of the inverse-square tail bound. -/
theorem wt_sq_sum_le {s : Finset ℕ} (hs : ∀ i ∈ s, 1000 < i) :
    ∑ i ∈ s, wt i ^ 2 ≤ 1 / 1000 := by
  let N := s.sup id + 1001
  have hsub : s ⊆ Ico 1001 N := by
    intro i hi
    have h : i ≤ s.sup id := Finset.le_sup (f := id) hi
    exact mem_Ico.mpr ⟨hs i hi, by unfold N; omega⟩
  let f : ℕ → ℝ := fun i => wt (i - 1)
  calc
    _ ≤ ∑ i ∈ Ico 1001 N, wt i ^ 2 := sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ i ∈ Ico 1001 N, (f i - f (i + 1)) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := (mem_Ico.mp hi).1
      have hi1 : 1 ≤ i := by omega
      have hi2 : (1 : ℝ) < i := by exact_mod_cast (show 1 < i by omega)
      simp only [f, wt, Nat.add_sub_cancel, Nat.cast_sub hi1, Nat.cast_one]
      have hi3 : (0 : ℝ) < i - 1 := sub_pos.mpr hi2
      have hi4 : (0 : ℝ) < i := by linarith
      field_simp
      linarith
    _ = f 1001 - f N := by
      rw [← neg_inj, ← Finset.sum_neg_distrib]
      simp only [neg_sub]
      exact Finset.sum_Ico_sub _ (by unfold N; omega)
    _ ≤ 1 / 1000 := by
      have h := wt_nonneg (N-1)
      have he : f 1001 = 1/1000 := by norm_num [f, wt]
      exact (sub_le_self _ h).trans_eq he

/-- A union bound allowing arbitrary nonnegative weights. -/
theorem sum_cover_le {ι β : Type*} {s : Finset ι} {t : Finset β}
    (bad : β → Finset ι) (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hs : ∀ x ∈ s, ∃ b ∈ t, x ∈ bad b) :
    ∑ x ∈ s, w x ≤ ∑ b ∈ t, ∑ x ∈ bad b, w x := by
  calc
    _ ≤ ∑ x ∈ s, ∑ b ∈ t, (if x ∈ bad b then w x else 0) := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨b, hb, hxb⟩ := hs x hx
      simpa only [hxb, ↓reduceIte] using (single_le_sum
        (f := fun c => if x ∈ bad c then w x else 0)
        (fun _ _ => by split <;> simp [hw]) hb)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun b _ => ?_
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ hx => (mem_filter.mp hx).2)
        (fun x _ _ => hw x)



/-- Prime divisors of a proposed square part impose coprimality conditions. -/
def loss (m : ℕ) : ℝ := ∑ p ∈ m.primeFactors, wt p

lemma loss_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    loss (m*n) ≤ loss m + loss n := by
  unfold loss
  rw [Nat.primeFactors_mul hm.ne' hn.ne']
  exact (le_add_of_nonneg_right (show 0 ≤ ∑ p ∈ m.primeFactors ∩ n.primeFactors, wt p from
    sum_nonneg fun i _ => wt_nonneg i)).trans_eq sum_union_inter

@[simp] lemma loss_one : loss 1 = 0 := by simp [loss]

/-- Positive integers up to the slot cutoff avoiding the small primes. -/
def pool (W Y : ℕ) : Finset ℕ := (Icc 1 Y).filter (fun m => m.Coprime W)

lemma mem_pool {W Y m : ℕ} : m ∈ pool W Y ↔ 0 < m ∧ m ≤ Y ∧ m.Coprime W := by
  simp only [pool, mem_filter, mem_Icc, and_assoc, Nat.succ_le_iff]

theorem pool_lower {W : ℕ} (hW : 0 < W) (y : ℕ) :
    Real.log (y + 1 : ℕ) / W ≤ ∑ m ∈ pool W (W*y), wt m := by
  let f := fun i : ℕ => W * i + 1
  have hinj : Set.InjOn f ↑(range y) := by
    intro i _ j _ he
    exact mul_left_cancel₀ hW.ne' (Nat.add_right_cancel he)
  have hsub : (range y).image f ⊆ pool W (W*y) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    have hi' := Nat.mul_le_mul_left W (mem_range.mp hi : i+1 ≤ y)
    rw [Nat.mul_succ] at hi'
    exact mem_pool.mpr ⟨by unfold f; omega, by unfold f; omega,
      by rw [show f i = W*i+1 by rfl, Nat.coprime_mul_left_add_left]; simp [Nat.Coprime]⟩
  calc
    _ ≤ (harmonic y : ℝ) / W := by gcongr; exact log_add_one_le_harmonic _
    _ = ∑ i ∈ range y, wt (W*(i+1)) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, sum_div]
      refine sum_congr rfl fun i _ => ?_
      simp [wt, div_eq_mul_inv, mul_comm]
    _ ≤ ∑ k ∈ (range y).image f, wt k := by
      rw [sum_image hinj]
      refine sum_le_sum fun i _ => ?_
      have he : 0 < f i := by unfold f; omega
      have hi : f i ≤ W * (i+1) := by unfold f; rw [Nat.mul_succ]; omega
      unfold wt
      gcongr
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => wt_nonneg i)

theorem pool_multiples_le {p : ℕ} (hp : 0 < p) (W Y : ℕ) :
    ∑ m ∈ pool W Y with p ∣ m, wt m ≤ wt p * ∑ m ∈ pool W Y, wt m := by
  have hsub : (pool W Y).filter (p ∣ ·) ⊆ (pool W Y).image (p * ·) := by
    intro m hm
    obtain ⟨hm', k, rfl⟩ := mem_filter.mp hm
    obtain ⟨hm0, hmY, hmW⟩ := mem_pool.mp hm'
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro he; simp [he] at hm0)
    exact mem_image.mpr ⟨k, mem_pool.mpr ⟨hk,
      (Nat.le_of_dvd hm0 (dvd_mul_left k p)).trans hmY,
      Nat.Coprime.of_dvd_left (dvd_mul_left k p) hmW⟩, rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => wt_nonneg i)).trans_eq ?_
  rw [sum_image (fun _ _ _ _ h => mul_left_cancel₀ hp.ne' h), Finset.mul_sum]
  exact sum_congr rfl fun i _ => wt_mul _ _

theorem pool_loss_le {W : ℕ} (hW : SmallMod W) (Y : ℕ) :
    ∑ m ∈ pool W Y, wt m * loss m ≤ (1/1000) * ∑ m ∈ pool W Y, wt m := by
  let s := Icc 1001 Y
  have hs : ∀ p ∈ s, 1000 < p := fun _ hp => (mem_Icc.mp hp).1
  have hsum (m) (hm : m ∈ pool W Y) :
      loss m ≤ ∑ p ∈ s, (if p ∣ m then wt p else 0) := by
    rw [← sum_filter]
    obtain ⟨hm0, hmY, hmW⟩ := mem_pool.mp hm
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => wt_nonneg i)
    intro p hp
    obtain ⟨hpp, hpm, _⟩ := Nat.mem_primeFactors.mp hp
    have hi : 1000 < p := by
      by_contra! hh
      exact (hpp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hpm hmW))
        (hW.dvd hpp.pos hh)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hi, (Nat.le_of_dvd hm0 hpm).trans hmY⟩, hpm⟩
  calc
    _ ≤ ∑ m ∈ pool W Y, wt m * ∑ p ∈ s, (if p ∣ m then wt p else 0) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hsum i hi) (wt_nonneg i)
    _ = ∑ p ∈ s, (∑ m ∈ pool W Y with p ∣ m, wt m) * wt p := by
      simp only [Finset.mul_sum]
      rw [sum_comm]
      simp only [sum_filter, sum_mul, mul_ite, ite_mul, zero_mul, mul_zero]
    _ ≤ ∑ p ∈ s, wt p ^ 2 * ∑ m ∈ pool W Y, wt m := by
      refine sum_le_sum fun p hp => ?_
      have hp0 : 0 < p := lt_trans (by decide) (hs p hp)
      exact (mul_le_mul_of_nonneg_right (pool_multiples_le hp0 W Y) (wt_nonneg p)).trans_eq
        (by ring)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (wt_sq_sum_le hs) (sum_nonneg fun _ _ => wt_nonneg _)


end BeyondBox.TwistLogTest
