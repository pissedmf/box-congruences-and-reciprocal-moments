module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Prod

/-!
# Exact rounded lengths and a cover of the benchmark box
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProjectedBoxes

open Real

def side (p : ℕ) (s : ℝ) : ℕ := ⌊(p : ℝ)^s⌋₊

/-- A convenient number of possible tile indices, allowing a partial last tile. -/
def pieces (p : ℕ) (η : ℝ) : ℕ := ⌈2*(p : ℝ)^η⌉₊

def inTile (w k i : ℕ) : Prop := k*w ≤ i ∧ i < (k+1)*w

variable {p : ℕ} {s η ξ : ℝ}

theorem side_upper (p : ℕ) (s : ℝ) : (side p s : ℝ) ≤ (p : ℝ)^s :=
  Nat.floor_le (by positivity)

theorem side_pos (hp : 1 < p) (hs : 0 ≤ s) : 0 < side p s :=
  Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hp.le) hs)

theorem side_shorten (hp : 1 < p) (hη : 0 ≤ η) (s : ℝ) :
    side p (s-η) ≤ side p s :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.le)
    (sub_le_self _ hη))

theorem tile_cover (hp : 1 < p) (hη : η ≤ s) {i : ℕ} (hi : i < side p s) :
    ∃ k ∈ range (pieces p η), inTile (side p (s-η)) k i := by
  let w := side p (s-η)
  have hw : 0 < w := side_pos hp (sub_nonneg.mpr hη)
  have hwp : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hw' : (p:ℝ)^(s-η) ≤ 2*(w:ℝ) := by
    have : (p:ℝ)^(s-η) < (w:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hpp : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hb : side p s ≤ pieces p η * w := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    calc
      _ ≤ (p:ℝ)^s := side_upper _ _
      _ = (p:ℝ)^η * (p:ℝ)^(s-η) := by rw [← Real.rpow_add hpp, show η+(s-η) = s by ring]
      _ ≤ (p:ℝ)^η * (2*w) := mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = 2*(p:ℝ)^η * w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  refine ⟨i/w, mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr (hi.trans_le hb)),
    Nat.div_mul_le_self _ _,?_⟩
  exact (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)

theorem volume (hp : 1 < p) :
    side p (1/4)^2 * side p (1/2) ≤ p := by
  have h : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ ((p:ℝ)^(1/4:ℝ))^2 * (p:ℝ)^(1/2:ℝ) := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (side_upper _ _) _)
        (side_upper _ _) (by positivity) (by positivity)
    _ = _ := by
      rw [pow_two, ← Real.rpow_add h, ← Real.rpow_add h,
        show (1/4:ℝ) + 1/4 + 1/2 = 1 by norm_num, Real.rpow_one]

private theorem pieces_le (hp : 1 < p) (hη : 0 ≤ η) :
    (pieces p η : ℝ) ≤ 3*(p:ℝ)^η := by
  have h : 1 ≤ (p:ℝ)^η := Real.one_le_rpow (by exact_mod_cast hp.le) hη
  have hc : (pieces p η : ℝ) < 2*(p:ℝ)^η + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

def labels (p : ℕ) (ξ : ℝ) :=
  range (pieces p ξ) ×ˢ range (pieces p ξ) ×ˢ range (pieces p (2*ξ))

theorem label_bound (hp : 1 < p) (hξ : 0 < ξ) :
    ((labels p ξ).card : ℝ) ≤ 27 * (p:ℝ)^(4*ξ) := by
  have h : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  simp only [labels, card_product, card_range, Nat.cast_mul]
  apply (mul_le_mul (pieces_le hp hξ.le) (mul_le_mul (pieces_le hp hξ.le)
    (pieces_le hp (show 0 ≤ 2*ξ by positivity)) (by positivity) (by positivity))
    (by positivity) (by positivity)).trans
  rw [show 4*ξ = ξ + (ξ + 2*ξ) by ring, Real.rpow_add h, Real.rpow_add h]
  exact le_of_eq (by ring)

theorem benchmark_cover (hp : 1 < p) (hξ : ξ < 1/8) {x y z : ℕ}
    (hx : x < side p (1/4)) (hy : y < side p (1/4)) (hz : z < side p (1/2)) :
    ∃ k ∈ labels p ξ, inTile (side p (1/4-ξ)) k.1 x ∧
      inTile (side p (1/4-ξ)) k.2.1 y ∧ inTile (side p (1/2-2*ξ)) k.2.2 z := by
  obtain ⟨i,hi,hi'⟩ := tile_cover hp (show ξ ≤ 1/4 by linarith) hx
  obtain ⟨j,hj,hj'⟩ := tile_cover hp (show ξ ≤ 1/4 by linarith) hy
  obtain ⟨k,hk,hk'⟩ := tile_cover hp (show 2*ξ ≤ 1/2 by linarith) hz
  exact ⟨(i,j,k),mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,hk⟩⟩,hi',hj',hk'⟩

end BeyondBox.ProjectedBoxes
