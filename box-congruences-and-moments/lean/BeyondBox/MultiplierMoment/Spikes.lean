module

public import BeyondBox.MultiplierMoment.Arithmetic

/-!
# Harmonic weights on products of two signed frequencies and a positive target
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open BeyondBox.Pairs BeyondBox.Pairs.Targets

variable {f i j B K : ℕ} {T : ℝ} {L : Finset ℤ}

def short (f i : ℕ) := min i (f - i)

theorem short_pos (hi : i ∈ Ico 1 f) : 0 < short f i := by
  have := mem_Ico.mp hi
  unfold short
  omega

theorem short_lt (hi : i ∈ Ico 1 f) : short f i < f :=
  (min_le_left _ _).trans_lt (mem_Ico.mp hi).2

theorem short_recover (hi : i ∈ Ico 1 f) (hj : j ∈ Ico 1 f)
    (he : short f i = short f j) (hb : decide (i ≤ f - i) = decide (j ≤ f - j)) : i = j := by
  have hx := mem_Ico.mp hi
  have hy := mem_Ico.mp hj
  have hh : i ≤ f - i ↔ j ≤ f - j := by
    constructor
    · intro h; exact of_decide_eq_true (hb.symm.trans (decide_eq_true h))
    intro h; exact of_decide_eq_true (hb.trans (decide_eq_true h))
  unfold short at he
  omega

theorem short_sign (hi : i ∈ Ico 1 f) :
    (i : ZMod f) = short f i ∨ (i : ZMod f) = - (short f i : ZMod f) := by
  rcases min_choice i (f - i) with h | h
  · exact .inl (by rw [short, h])
  right
  simp [short, h, Nat.cast_sub (mem_Ico.mp hi).2.le]

theorem short_geom [NeZero f] (hi : i ∈ Ico 1 f) (N : ℕ) :
    ‖progression (i : ZMod f) N‖ ≤ 2 * ((f : ℝ) / short f i) := by
  refine (geometric hi N).trans ?_
  rw [Targets.weight, two_mul]
  have hp : 0 < (short f i : ℝ) := Nat.cast_pos.mpr (short_pos hi)
  exact add_le_add (div_le_div_of_nonneg_left (by positivity) hp (Nat.cast_le.mpr (min_le_left _ _)))
    (div_le_div_of_nonneg_left (by positivity) hp (Nat.cast_le.mpr (min_le_right _ _)))

theorem harmonic_short (hf : 0 < f) :
    ∑ i ∈ Ico 1 f, (1 : ℝ) / short f i ≤ height f := by
  rw [← mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hf : (0 : ℝ) < f), mul_sum]
  refine le_trans ?_ (total f)
  apply sum_le_sum
  intro i _
  rw [← mul_div_assoc, mul_one, Targets.weight, short]
  rcases min_choice i (f - i) with h | h <;> rw [h]
  · exact le_add_of_nonneg_right (by positivity)
  exact le_add_of_nonneg_left (by positivity)

abbrev Index := ℕ × ℕ × ℤ

def spikes (f : ℕ) (L : Finset ℤ) := Ico 1 f ×ˢ (Ico 1 f ×ˢ L)

def size (f : ℕ) (x : Index) := short f x.1 * short f x.2.1 * x.2.2.toNat

def residue (f : ℕ) (x : Index) : ZMod f := (x.1 : ZMod f) * x.2.1 * x.2.2

theorem height_sign {x : Index} (hx : x ∈ spikes f L) (hL : L ⊆ initial K) :
    residue f x = (size f x : ZMod f) ∨ residue f x = - (size f x : ZMod f) := by
  obtain ⟨hi, hj, hr⟩ := (show x.1 ∈ Ico 1 f ∧ x.2.1 ∈ Ico 1 f ∧ x.2.2 ∈ L by
    simpa only [spikes, mem_product] using hx)
  have hp := mem_initial.mp (hL hr)
  have hh : (x.2.2.toNat : ZMod f) = (x.2.2 : ZMod f) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  unfold residue size
  rcases short_sign hi with h | h <;> rcases short_sign hj with e | e <;>
    simp only [Nat.cast_mul, hh, h, e, neg_mul, mul_neg, neg_neg] <;> simp

theorem size_bounds {x : Index} (hx : x ∈ spikes f L) (hL : L ⊆ initial K) :
    0 < size f x ∧ size f x ≤ f * f * K := by
  simp only [spikes, mem_product] at hx
  have hp := mem_initial.mp (hL hx.2.2)
  exact ⟨Nat.mul_pos (Nat.mul_pos (short_pos hx.1) (short_pos hx.2.1)) (by omega),
    Nat.mul_le_mul (Nat.mul_le_mul (short_lt hx.1).le (short_lt hx.2.1).le) (by omega)⟩

theorem size_multiplicity (hT : Cost B T) (hL : L ⊆ initial K) (w : ℕ) (hw : w ≤ B) :
    (((spikes f L).filter fun x => size f x = w).card : ℝ) ≤ 4 * T ^ 2 := by
  let code (x : Index) := (short f x.1, short f x.2.1,
    decide (x.1 ≤ f - x.1), decide (x.2.1 ≤ f - x.2.1))
  let pool := w.divisors ×ˢ (w.divisors ×ˢ ((univ : Finset Bool) ×ˢ (univ : Finset Bool)))
  have hh : ((spikes f L).filter fun x => size f x = w).card ≤ pool.card := by
    refine card_le_card_of_injOn code ?_ ?_
    · intro x hx
      obtain ⟨hx, he⟩ := mem_filter.mp hx
      have hne : w ≠ 0 := he ▸ (size_bounds hx hL).1.ne'
      have h1 : short f x.1 ∣ w := by rw [← he, size]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have h2 : short f x.2.1 ∣ w := by rw [← he, size]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h1, hne⟩, mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨h2, hne⟩, mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩⟩
    intro x hx y hy he
    obtain ⟨hx, h1⟩ := mem_filter.mp hx
    obtain ⟨hy, h2⟩ := mem_filter.mp hy
    simp only [spikes, mem_product] at hx hy
    simp only [code, Prod.mk.injEq] at he
    have hi := short_recover hx.1 hy.1 he.1 he.2.2.1
    have hj := short_recover hx.2.1 hy.2.1 he.2.1 he.2.2.2
    have he' := h1.trans h2.symm
    rw [size, hi, hj, size] at he'
    have hr := Nat.mul_left_cancel (Nat.mul_pos (short_pos hy.1) (short_pos hy.2.1)) he'
    have h3 := mem_initial.mp (hL hx.2.2)
    have h4 := mem_initial.mp (hL hy.2.2)
    exact Prod.ext hi (Prod.ext hj (by omega))
  refine (Nat.cast_le.mpr hh).trans ?_
  simp only [pool, card_product, card_univ, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  have ht := hT.pos
  calc
    _ ≤ T * (T * (2 * 2)) := by have := hT.tau w hw; gcongr
    _ = _ := by ring

def price (f w : ℕ) := 1 + (w : ℝ) / f

theorem price_pos (f w : ℕ) : 0 < price f w := by unfold price; positivity

private theorem class_harmonic [NeZero f] (hT : Cost B T) (z : ZMod f) :
    ∑ w ∈ range B with ((w : ℕ) : ZMod f) = z, (price f w)⁻¹ ≤ T := by
  have hh : ∑ i ∈ range B, (1 : ℝ) / (1 + i) ≤ T := by
    refine (Thin.harmonic B).trans (le_trans ?_ (hT.harm _ le_rfl))
    unfold height
    linarith [Real.log_nonneg (by simp : (1 : ℝ) ≤ 1 + B)]
  let S := (range B).filter fun w : ℕ => (w : ZMod f) = z
  have hi : Set.InjOn (fun w => w / f) S := by
    intro x hx y hy h
    obtain ⟨_, hx⟩ := mem_filter.mp hx
    obtain ⟨_, hy⟩ := mem_filter.mp hy
    have he := congrArg ZMod.val (hx.trans hy.symm)
    rw [ZMod.val_natCast, ZMod.val_natCast] at he
    change x / f = y / f at h
    exact (Nat.mod_add_div x f).symm.trans (by rw [he, h, Nat.mod_add_div])
  have hs : S.image (fun w => w / f) ⊆ range B := by
    refine image_subset_iff.mpr fun w hw => mem_range.mpr ?_
    exact (Nat.div_le_self w f).trans_lt (mem_range.mp (mem_filter.mp hw).1)
  have he := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (1 : ℝ) / (1 + i)) hs
    (by intros; positivity)
  rw [sum_image hi] at he
  refine le_trans ?_ (he.trans hh)
  apply sum_le_sum
  intro w _
  rw [price, ← one_div]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (add_le_add_right Nat.cast_div_le _)

theorem product_row [NeZero f] (hT : Cost B T) (hb : f * f * K < B) (hL : L ⊆ initial K)
    (z : ZMod f) :
    ∑ x ∈ spikes f L with residue f x = z, (price f (size f x))⁻¹ ≤ 8 * T ^ 3 := by
  let Y (z : ZMod f) := (range B).filter fun w : ℕ => (w : ZMod f) = z
  let X := (spikes f L).filter fun x => residue f x = z
  have ht := hT.pos
  have hx (x) (h : x ∈ X) : size f x ∈ Y z ∪ Y (-z) := by
    obtain ⟨hx, h1⟩ := mem_filter.mp h
    have hv := mem_range.mpr (((size_bounds hx hL).2).trans_lt hb)
    rcases height_sign hx hL with h2 | h2
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hv, h2.symm.trans h1⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hv, by rw [← h1, h2, neg_neg]⟩))
  have hrow (w) (hw : w ∈ Y z ∪ Y (-z)) : ((X.filter (fun x => size f x = w)).card : ℝ) ≤
      4 * T ^ 2 := by
    have hv : w ∈ range B := (union_subset (filter_subset _ _) (filter_subset _ _)) hw
    refine le_trans ?_ (size_multiplicity (f := f) hT hL w (mem_range.mp hv).le)
    exact Nat.cast_le.mpr (card_le_card fun x hx => by
      obtain ⟨hx, h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, h⟩)
  refine (sum_fibres_le (s := X) (t := Y z ∪ Y (-z)) (T := 4 * T ^ 2) (size f) hx hrow (fun w => (price f w)⁻¹)
    (fun w _ => (inv_pos.mpr (price_pos f w)).le)).trans ?_
  have hy : (∑ w ∈ Y z ∪ Y (-z), (price f w)⁻¹) ≤ T + T := by
    refine le_trans ?_ (add_le_add (class_harmonic hT z) (class_harmonic hT (-z)))
    refine le_trans (le_add_of_nonneg_right
      (show 0 ≤ ∑ w ∈ Y z ∩ Y (-z), (price f w)⁻¹ from
        sum_nonneg fun w _ => (inv_pos.mpr (price_pos f w)).le)) ?_
    exact sum_union_inter.le
  exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq (by ring)

end BeyondBox.MultiplierMoment
