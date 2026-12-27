module

public import BoxMoments.Lines.Size
public import Mathlib.Data.ZMod.Basic

/-!
# Elementary counts of products in one residue class
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.AdjacentWeights

variable {q H : ℕ} {D T U B : ℝ}

/-- One divisor bound for every product in the proof. -/
structure DivBound (q : ℕ) (D : ℝ) : Prop where
  one : 1 ≤ D
  bound : ∀ n : ℕ, 0 < n → n ≤ q^2 → (n.divisors.card : ℝ) ≤ D

open Filter

theorem eventual_divBound {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, DivBound q ((q : ℝ)^ε) := by
  filter_upwards [BoxMoments.Lines.divisor (show 0 < 2 by decide)
    (show 0 < 4 * ε by positivity), eventually_ge_atTop 1] with q hq hq'
  refine ⟨Real.one_le_rpow (by exact_mod_cast hq') h.le, ?_⟩
  simpa only [show 4 * ε / 4 = ε by ring] using hq

theorem cover_bound {α β : Type*} (s : Finset α) (t : Finset β) (v : β → Finset α)
    (h : ∀ u ∈ s, ∃ i ∈ t, u ∈ v i)
    (hm : ∀ i ∈ t, ((v i).card : ℝ) ≤ B) : (s.card : ℝ) ≤ t.card * B := by
  have hsub : s ⊆ t.biUnion v := fun u hu => mem_biUnion.mpr (h u hu)
  calc
    _ ≤ ((∑ i ∈ t, (v i).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ _ := by
      rw [Nat.cast_sum]
      simpa only [nsmul_eq_mul] using sum_le_card_nsmul t _ B hm

def products (c : ZMod q) (B : ℝ) : Finset ℕ :=
  (Icc 1 ⌊B⌋₊).filter fun m => (m : ZMod q) = c

theorem count_products [NeZero q] (c : ZMod q) (hB : 0 ≤ B) :
    ((products c B).card : ℝ) ≤ 1 + B / q := by
  have bound := card_le_card_of_injOn (s := products c B) (t := range (⌊B⌋₊ / q + 1))
    (fun m => m / q) (by
      intro m hm
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hm).1).2))) (by
      intro m hm n hn e
      have h := congrArg ZMod.val ((mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm)
      simp only [ZMod.val_natCast] at h
      change m / q = n / q at e
      rw [← Nat.mod_add_div m q,h,e,Nat.mod_add_div])
  rw [card_range] at bound
  apply (Nat.cast_le (α := ℝ) |>.mpr bound).trans
  rw [Nat.cast_add,Nat.cast_one,add_comm]
  exact add_le_add_right (Nat.cast_div_le.trans
    (div_le_div_of_nonneg_right (Nat.floor_le hB) (by positivity))) _

def factors (c : ZMod q) (B : ℝ) := (products c B).biUnion Nat.divisors

theorem count_factors [NeZero q] (c : ZMod q) (hd : DivBound q D)
    (hB : 0 ≤ B) (hq : B ≤ (q : ℝ)^2) :
    ((factors c B).card : ℝ) ≤ (1 + B / q) * D := by
  refine (cover_bound _ (products c B) Nat.divisors
    (fun _ h => mem_biUnion.mp h) (B := D) ?_).trans
      (mul_le_mul_of_nonneg_right (count_products c hB) (by linarith [hd.one]))
  intro m hm
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hm).1
  apply hd.bound m h₁
  have hl := ((Nat.le_floor_iff hB).mp h₂).trans hq
  exact_mod_cast hl

/-- Union over small targets. Neither the modulus nor the targets need be prime. -/
theorem short_denominators [NeZero q] (hd : DivBound q D)
    (ht : 0 ≤ T) (hu : 0 ≤ U) (hq : H * U ≤ (q : ℝ)^2)
    (s : Finset ℕ) (c : ZMod q)
    (h : ∀ u ∈ s, u ∈ Icc 1 H ∧ ∃ k z : ℕ, 0 < k ∧ (k : ℝ) ≤ T ∧ 0 < z ∧
      (z : ℝ) ≤ U ∧ (u : ZMod q) * z = c * k) :
    (s.card : ℝ) ≤ T * ((1 + H * U / q) * D) := by
  have hb : 0 ≤ (H : ℝ) * U := by positivity
  refine (cover_bound _ (Icc 1 ⌊T⌋₊) (fun k => factors (c*(k : ZMod q)) (H * U))
    ?_ (fun _ _ => count_factors _ hd hb hq)).trans ?_
  · intro u he
    obtain ⟨hi,k,z,hk,htk,hz,huz,hc⟩ := h u he
    obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hi
    have hm := Nat.mul_pos hu₁ hz
    refine ⟨k,mem_Icc.mpr ⟨hk,Nat.le_floor htk⟩,mem_biUnion.mpr
      ⟨u*z,mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,Nat.le_floor ?_⟩,?_⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hm.ne'⟩⟩⟩
    · rw [Nat.cast_mul]
      exact mul_le_mul (Nat.cast_le.mpr hu₂) huz (by positivity) (by positivity)
    · rwa [Nat.cast_mul]
  have : 0 ≤ D := le_trans zero_le_one hd.one
  simp only [Nat.card_Icc,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le ht) (by positivity)

end BeyondBox.AdjacentWeights
