module

public import BeyondBox.TwistDirections.Retained
public import BeyondBox.TwistDirections.LongTail
public import BeyondBox.TwistDirections.ShortTail

/-!
# Controlling the actual discarded vectors in both parameter ranges
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistDirections

variable {n : ℕ} {P V W : Type*} {T : Profiles n P} {J : Finset (Fin n)}
  {α η X C E z v M : ℝ} {K : ℕ} {G : Census T V J α η X C E}

namespace Rows

/-- Short-range inputs at a single additional square divisor q. The filtered
count includes the divisor multiplicity of each primitive vector. -/
structure ShortData (D : Rows G W v z K) (M : ℝ) where
  a : V → ℕ
  b : V → ℕ
  split : ∀ y ∈ D.discarded, (D.row y.1).q y.2.2 = a y.2.2 * b y.2.2
  coprime : ∀ y ∈ D.discarded,
    0 < a y.2.2 ∧ 0 < b y.2.2 ∧ (a y.2.2).Coprime (b y.2.2)
  growth : ∀ y ∈ D.discarded,
    (a y.2.2:ℝ) ≤ (M * X^(3*heightExp α/2))^2 ∧
    (b y.2.2:ℝ) ≤ (M * X^(3*heightExp α/2))^2
  root_bound : ∀ q : ℕ, Real.sqrt (X^(truncExp false η)) < (q:ℝ) →
    ((D.discarded.filter fun y => q^2 ∣ a y.2.2 ∨ q^2 ∣ b y.2.2).card:ℝ) ≤
      M * (1 + (X^(heightExp α))^2 * (1/(q:ℝ)^2))

/-- The real region of the long-range sieve and the divisor multiplicity.
No count for large square parts is assumed. -/
structure LongData (D : Rows G W v z K) (M : ℝ) (h q : V → ℝ) : Prop where
  height : ∀ y ∈ D.discarded, 0 ≤ h y.2.2 ∧ h y.2.2 ≤ T.dilation X y.1 / η
  square : ∀ y ∈ D.discarded, q y.2.2 = (D.row y.1).sq y.2.2
  mult : ∀ u : V, ((D.discarded.filter fun y => y.2.2 = u).card:ℝ) ≤ M

private theorem threshold {A : ℝ} {D : Rows G W v z ⌊A⌋₊}
    {y : Entry P V} (hy : y ∈ D.discarded) : A < (y.2.1:ℝ) := by
  have hk := (mem_Ioc.mp (D.mem_discarded.mp hy).2.1).1
  exact (Nat.lt_floor_add_one A).trans_le (by exact_mod_cast Nat.succ_le_of_lt hk)

theorem ShortData.bound {D : Rows G W v z ⌊X^(truncExp false η)⌋₊}
    (H : D.ShortData M) (h : Margins false α η X M) :
    (D.discarded.card:ℝ) ≤ 3 * (Real.sqrt X / M) := by
  have hx : 0 < X := zero_lt_one.trans h.xpos
  have hm := h.mpos
  have hp : ∀ y ∈ D.discarded,
      y.2.1 ^ 2 ∣ H.a y.2.2 * H.b y.2.2 ∧
      Real.sqrt (X^(truncExp false η))^2 < (y.2.1:ℝ) := by
    intro y hy
    rw [Real.sq_sqrt (by positivity), ← H.split y hy]
    exact ⟨dvd_trans (pow_dvd_pow_of_dvd (dvd_mul_left _ _) _) (D.mem_discarded.mp hy).2.2.2,
      threshold (D := D) hy⟩
  refine (short_tail D.discarded (fun y => H.a y.2.2) (fun y => H.b y.2.2)
    (fun y => y.2.1) (by positivity) (by positivity) hm.le H.coprime hp H.growth
    H.root_bound).trans ?_
  have h1 := save_power h.budget (by positivity : 0 ≤ X^(3*heightExp α/2)) (h.cubic rfl)
    (by decide : 2 < 20)
  have h2 := h.mixed_saved
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith

theorem LongData.bound {D : Rows G W v z ⌊X^(truncExp true η)⌋₊} {h q : V → ℝ}
    (H : D.LongData M h q) (U : Margins true α η X M) (hα : α ≤ 1/8)
    (hη : 0 < η) (hr : (η⁻¹)^2 ≤ M) (hb : BoxControl h q (X^2) M) :
    (D.discarded.card:ℝ) ≤ 3 * (Real.sqrt X / M) := by
  have hx : 0 < X := zero_lt_one.trans U.xpos
  have hm := U.mpos
  let W : LongWitness D.discarded h q X M (Real.sqrt X) (X^(truncExp true η)) :=
    { tag := fun y => y.2.2
      m := fun y => T.m y.1
      size := by
        intro y hy
        have hl : 1 ≤ (T.m y.1:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (T.mpos y.1)
        refine ⟨hl, (T.modulus_le U.xpos hη (D.mem_discarded.mp hy).1).trans ?_⟩
        exact (Real.rpow_le_rpow_of_exponent_le U.xpos.le
          (by unfold cutoffExp; linarith : cutoffExp α η ≤ 1)).trans_eq (Real.rpow_one X)
      height := by
        intro y hy
        have h1 := pow_le_pow_left₀ (H.height y hy).1 (H.height y hy).2 2
        rw [div_eq_mul_inv, mul_pow, T.dilation_sq hx] at h1
        refine h1.trans ?_
        exact (mul_le_mul_of_nonneg_left hr (by positivity :
          0 ≤ Real.sqrt X * (T.m y.1:ℝ))).trans_eq (by ring)
      square := by
        intro y hy
        obtain ⟨_,hk,hy',hd⟩ := D.mem_discarded.mp hy
        rw [H.square y hy, mul_comm]
        have hT : 0 < y.2.1 := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hk).1
        have hp := (D.row y.1).pos _ hy'
        rw [(D.row y.1).split _ hy', square_divisibility
          ((D.row y.1).sf _ hy') hp (mul_pos (T.mpos _) hT)] at hd
        exact (mul_le_mul_of_nonneg_left (threshold (D := D) hy).le
          (Nat.cast_nonneg (T.m y.1))).trans (by exact_mod_cast Nat.le_of_dvd hp hd)
      mult := H.mult }
  refine (W.bound U.large U.budget (Real.one_le_sqrt.mpr U.xpos.le) U.index_one U.coarse hb).trans ?_
  have h1 := U.unit (by decide : 3 < 20)
  have h2 := U.trunc_saved (by decide : 4 < 20)
  have he := mul_le_mul_of_nonneg_right U.dyadic
    (by positivity : 0 ≤ M * (M * (1 + 2*M*Real.sqrt X / X^(truncExp true η))))
  simp only [div_eq_mul_inv] at h1 h2 he ⊢
  linarith

end Rows

end BeyondBox.TwistDirections
