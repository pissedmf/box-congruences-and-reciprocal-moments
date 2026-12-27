module

public import BeyondBox.RadicalBound.Source
public import BeyondBox.GranvilleTwists.Kernel
public import Mathlib.Data.Set.Card

/-!
# The two radical estimates with actual set cardinalities and signed kernels
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open GranvilleTwists OAI.NumberTheory.Vojta Real

variable {A : Type*} {H : A → ℝ} {F : A → ℤ} {n j : ℕ}

/-- Record finiteness as well as the bound, since `ncard` alone would
vanish on an infinite set. -/
def CardBound (S : Set A) (B : ℝ) := S.Finite ∧ (S.ncard : ℝ) ≤ B

theorem CardBound.of_finsets {S : Set A} {B : ℝ}
    (h : ∀ U : Finset A, (∀ x ∈ U, x ∈ S) → (U.card : ℝ) ≤ B) : CardBound S B := by
  have hs := finite_of_card_bound h
  refine ⟨hs, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hs]
  exact h hs.toFinset fun _ hx => hs.mem_toFinset.mp hx

/-- The two parts of the radical lemma for signed values. -/
def RadicalEstimate (H : A → ℝ) (F : A → ℤ) (n j : ℕ) : Prop :=
  let W := weight H (fun x => (F x).natAbs) n
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    (∀ x, W x ≤ C * H x ^ ((j : ℝ) + ε)) ∧
    ∀ X Y : ℝ, 2 ≤ X → 1 ≤ Y →
      CardBound {x | X ≤ H x ∧ H x < 2 * X ∧ Y ≤ W x} (C * X ^ ε * (1 + X ^ j / Y))

/-- Both parameter truncations, with a single saving exponent. The
second set has no restriction at all on the twist size. -/
def Truncation (H : A → ℝ) (F : A → ℤ) (n j : ℕ) : Prop :=
  ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
    let T := X ^ ((n : ℝ)⁻¹)
    let P := T ^ (1 + 1/400 : ℝ)
    let L := T ^ (1/100 : ℝ)
    let B := C * T ^ ((j : ℝ) - κ)
    CardBound {x | P < H x ∧ ((kernel (F x)).natAbs : ℝ) ≤ X} B ∧
    CardBound {x | H x ≤ P ∧ L < (squarePart (F x) : ℝ)} B

/-- Read a power saving on any finite subsample as one on the entire
set, with permission to decrease the saving exponent. -/
theorem Saving.bound {P : ℝ → A → Prop} (h : Saving j P) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ k c : ℝ, k ≤ κ → C ≤ c → ∀ T : ℝ, 1 ≤ T →
      CardBound {x | P T x} (c * T ^ ((j : ℝ) - k)) := by
  obtain ⟨κ, C, hκ, hC, hh⟩ := h
  refine ⟨κ, C, hκ, hC, fun k c hk hc T hT => CardBound.of_finsets (fun U hu => ?_)⟩
  exact (hh T hT U hu).trans (mul_le_mul hc
    (rpow_le_rpow_of_exponent_le hT (sub_le_sub_left hk _))
    (rpow_nonneg (zero_le_one.trans hT) _) (hC.le.trans hc))

/-- The line comparison itself has no degree-gap requirement. -/
theorem signed_radical_of_fixed (M : Models H (fun x => (F x).natAbs) n j)
    (g : Growth H (fun x => (F x).natAbs) n) (v : M.Fixed) :
    RadicalEstimate H F n j := by
  dsimp only [RadicalEstimate]
  intro ε he
  obtain ⟨hp, ht⟩ := M.estimates_of_fixed g v
  obtain ⟨C, hC, hc⟩ := hp.bound g ε he
  obtain ⟨D, -, hd⟩ := ht.dyadic g ε he
  refine ⟨max C D, hC.trans_le (le_max_left C D), fun x => (hc x).trans ?_, fun X Y hx hy => ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (rpow_nonneg (g.height_pos x).le _)
  have hX := zero_lt_two.trans_le hx
  have hY := zero_lt_one.trans_le hy
  apply CardBound.of_finsets
  intro U hU
  exact (hd X Y hx hy U hU).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))

theorem signed_estimates_of_fixed (M : Models H (fun x => (F x).natAbs) n j)
    (g : Growth H (fun x => (F x).natAbs) n) (v : M.Fixed)
    (hj : 0 < j) (hj' : j ≤ 2) (hn : 2 * j < n) :
    RadicalEstimate H F n j ∧ Truncation H F n j := by
  constructor
  · exact signed_radical_of_fixed M g v
  · obtain ⟨hp, ht⟩ := M.estimates_of_fixed g v
    obtain ⟨h₁, h₂⟩ := ht.truncate hp g (kernel := fun x => (kernel (F x)).natAbs)
      (m := squarePart ∘ F) (fun x => natAbs_decomp (F x)) hj hj' hn
    obtain ⟨k, C, hk, hC, hc⟩ := h₁.bound
    obtain ⟨l, D, hl, -, hd⟩ := h₂.bound
    refine ⟨min k l, max C D, lt_min hk hl, hC.trans_le (le_max_left C D), fun X hX => ?_⟩
    let T := X ^ ((n : ℝ)⁻¹)
    have hT : 1 ≤ T := one_le_rpow hX (by positivity)
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_le _ |>.trans_lt hn).ne'
    have ht : T ^ (n : ℝ) = X := rpow_inv_rpow (zero_le_one.trans hX) hn'
    have h := hc _ _ (min_le_left k l) (le_max_left C D) T hT
    rw [ht] at h
    exact ⟨h, hd _ _ (min_le_right k l) (le_max_right C D) T hT⟩

theorem signed_radical (M : Models H (fun x => (F x).natAbs) n j)
    (g : Growth H (fun x => (F x).natAbs) n) (v : TruncatedHeightInequality) :
    RadicalEstimate H F n j :=
  signed_radical_of_fixed M g (M.specialize v)

theorem signed_estimates (M : Models H (fun x => (F x).natAbs) n j)
    (g : Growth H (fun x => (F x).natAbs) n) (v : TruncatedHeightInequality)
    (hj : 0 < j) (hj' : j ≤ 2) (hn : 2 * j < n) :
    RadicalEstimate H F n j ∧ Truncation H F n j :=
  signed_estimates_of_fixed M g (M.specialize v) hj hj' hn

end BeyondBox.RadicalBound
