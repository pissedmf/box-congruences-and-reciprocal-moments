module

public import BeyondBox.CubicWeights.Tent

/-!
# Uniform padded supports and summation over integer intervals
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicWeights

open CubicFourier

def block (A L : ℝ) := Ico ⌊A - 3 * L⌋ ⌈A + L⌉

variable {A L r : ℝ}

theorem endpoints (A : ℝ) (hl : 0 ≤ L) : ⌊A - 3 * L⌋ ≤ ⌈A + L⌉ := by
  have h : (⌊A - 3 * L⌋ : ℝ) ≤ (⌈A + L⌉ : ℝ) :=
    (Int.floor_le _).trans ((show A - 3 * L ≤ A + L by linarith).trans (Int.le_ceil _))
  exact_mod_cast h

theorem block_size (A : ℝ) (hl : 1 ≤ L) : (#(block A L) : ℝ) ≤ 6 * L := by
  have h := Int.card_Ico_of_le _ _ (endpoints A (by linarith : 0 ≤ L))
  have e : (#(block A L) : ℝ) = (⌈A + L⌉ : ℝ) - ⌊A - 3 * L⌋ := by
    unfold block
    exact_mod_cast h
  rw [e]
  linarith [Int.ceil_lt_add_one (A + L), Int.lt_floor_add_one (A - 3*L)]

theorem block_mem (hr : 0 < r) (hu : r ≤ 1) (hl : 0 < L) {n : ℤ}
    (hn : seq A L r n ≠ 0) (t : ℤ) (ht : 0 ≤ t) (ht' : (t : ℝ) ≤ 2 * L) :
    n - t ∈ block A L := by
  obtain ⟨ha,hb⟩ := abs_lt.mp (seq_support hr hl hn)
  have hr' := mul_le_mul_of_nonneg_right hu hl.le
  have ht0 : (0 : ℝ) ≤ t := by exact_mod_cast ht
  have h₁ : (⌊A - 3 * L⌋ : ℝ) ≤ n - (t : ℝ) := by linarith [Int.floor_le (A - 3 * L)]
  have h₂ : n - (t : ℝ) < (⌈A + L⌉ : ℝ) := by linarith [Int.le_ceil (A + L)]
  exact mem_Ico.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

theorem block_supported (hr : 0 < r) (hu : r ≤ 1) (hl : 0 < L) :
    Supported (block A L) (seq A L r) := by
  intro n hn
  simpa using block_mem hr hu hl hn 0 (by decide) (by simp; linarith)

theorem block_corr (hr : 0 < r) (hu : r ≤ 1) (hl : 0 < L) {a b u v : ℤ}
    (ha : 0 ≤ a) (hz : 0 ≤ u) (ha' : (a : ℝ) ≤ L) (hz' : (u : ℝ) ≤ L) :
    Supported (block A L) (corr (corr (seq A L r) a b) u v) := by
  intro n hn
  have h : seq A L r (n + u + a) ≠ 0 := fun he => hn (by simp [corr,he])
  have e := block_mem hr hu hl h (u+a) (by omega) (by rw [Int.cast_add]; linarith)
  rwa [show n + u + a - (u + a) = n by omega] at e

theorem support_pair {A B M : ℝ} (hr : 0 < r) (hu : r ≤ 1) (hl : 1 ≤ L) (hm : 36 ≤ M) :
    Support (block A L ×ˢ block B L) (tensor (seq A L r) (seq B L r)) L M := by
  have hl' : 0 < L := by linarith
  constructor
  · rw [card_product, Nat.cast_mul]
    calc
      _ ≤ 6 * L * (6 * L) := mul_le_mul (block_size A hl) (block_size B hl)
        (by positivity) (by positivity)
      _ = 36 * L ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  intro x hx t h₁ h₂ h₃ h₄
  obtain ⟨hx₁,hx₂⟩ := mul_ne_zero_iff.mp hx
  exact mem_product.mpr ⟨block_mem hr hu hl' hx₁ _ h₁ h₃, block_mem hr hu hl' hx₂ _ h₂ h₄⟩

theorem telescope {a b : ℤ} (h : a ≤ b) (f : ℤ → ℝ) :
    ∑ n ∈ Ico a b, (f (n+1) - f n) = f b - f a := by
  let g (k : ℕ) := f (a + k)
  have e : ∑ n ∈ Ico a b, (f (n+1) - f n) =
      ∑ k ∈ range (b-a).toNat, (g (k+1) - g k) := by
    symm
    refine sum_bij' (fun k _ => a + k) (fun n _ => (n-a).toNat) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_range] at hk
      rw [mem_Ico]
      omega
    · intro n hn
      rw [mem_Ico] at hn
      rw [mem_range]
      omega
    · intros; omega
    · intro n hn
      rw [mem_Ico] at hn
      omega
    · intro k _
      simp [g,add_assoc]
  rw [e, sum_range_sub]
  dsimp [g]
  rw [show a + ((b-a).toNat : ℤ) = b by omega, add_zero]

end BeyondBox.CubicWeights
