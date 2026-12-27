module

public import BeyondBox.ModularMoment.Squares

/-!
# An exceptional square forces many nearby exceptional squares
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open Hyperbola
open scoped Topology

variable {c : ℤ} {q H l : ℕ} {e : ℝ}

theorem area_change (hq : 0 < q) (hl : l ≤ H) (hs : (l:ℝ) ≤ e*H/10) :
    ((H+l:ℕ):ℝ)^2 * density q ≤ (H:ℝ)^2 * density q + e * scale q H / 2 ∧
    (H:ℝ)^2 * density q ≤ ((H-l:ℕ):ℝ)^2 * density q + e * scale q H / 2 := by
  have hm : (3:ℝ) * l * H * density q ≤ e * scale q H / 2 := by
    refine (mul_le_mul_of_nonneg_left (density_le hq)
      (by positivity : (0:ℝ) ≤ 3 * l * H)).trans ?_
    unfold scale
    rw [← mul_div_assoc,mul_one, ← mul_div_assoc,div_right_comm]
    have hj := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) H)
    exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
  rw [Nat.cast_add,Nat.cast_sub hl]
  have hn := density_nn q
  have h' : (l:ℝ) ≤ H := Nat.cast_le.mpr hl
  constructor
  · apply le_trans _ (add_le_add le_rfl hm)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hn
  · apply le_trans _ (add_le_add le_rfl hm)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hn

/-- The finite implication separates the exponent bookkeeping from
the translation argument. The two nearby side lengths suffice. -/
theorem square_bound (hq : 0 < q) (he : 0 ≤ e) (hl : l ≤ H)
    (hQ : l ≤ q) (hs : (l:ℝ) ≤ e*H/10)
    (h : ∀ K, H-l ≤ K → K ≤ H+l → ∀ x y,
      sixth c q K x y < (l:ℝ)^2 * (e * scale q H / 2)^6)
    (u v : ℕ) : |discrepancy c q H u v| ≤ e * scale q H := by
  have hM : 0 ≤ e * scale q H / 2 := by unfold scale; positivity
  obtain ⟨ha,hb⟩ := area_change hq hl hs
  rw [abs_le]
  constructor
  · by_contra! hh
    apply (h (H-l) le_rfl (by omega) u v).not_ge
    refine many hM hQ u v fun i hi j hj => ?_
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hu : rect 1 c q (u+i) (v+j) (H-l) (H-l) ≤ rect 1 c q u v H H :=
      rect_mono (by omega) (by omega) (by omega) (by omega)
    refine le_trans ?_ (neg_le_abs _)
    unfold discrepancy at hh ⊢
    linarith only [hh,hb,hu]
  · by_contra! hh
    apply (h (H+l) (by omega) le_rfl (u+q-l) (v+q-l)).not_ge
    refine many hM hQ _ _ fun i hi j hj => ?_
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hu : rect 1 c q u v H H ≤ rect 1 c q (u+q-l+i) (v+q-l+j) (H+l) (H+l) := by
      rw [period]
      exact rect_mono (by omega) (by omega) (by omega) (by omega)
    refine le_trans ?_ (le_abs_self _)
    unfold discrepancy at hh ⊢
    linarith only [hh,ha,hu]

/-- It is enough to compare powers of real scales before introducing
the integer translations. The factor 2^8 is the fourth power of the
worst enlargement ratio for the area. -/
theorem sixth_small {B : ℝ} {K : ℕ} (hq : 0 < q) (hH : 0 < H) (he : 0 < e)
    (hK : (K:ℝ) ≤ 2*H) (hl : e*H/20 ≤ (l:ℝ)) (hB : 0 ≤ B)
    (hs : (2:ℝ)^8 * 20^2 * 2^6 * B * q^4 < e^8 * H^6) :
    B * scale q K ^ 4 * q^2 < (l:ℝ)^2 * (e * scale q H / 2)^6 := by
  have hu : scale q K ≤ 4 * scale q H := by
    unfold scale
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) hK 2).trans_eq (by ring)) (Nat.cast_nonneg _)
  have hn : 0 ≤ scale q K := by unfold scale; positivity
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hu 4) hB) (sq_nonneg (q:ℝ))) ?_
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hl 2) (by unfold scale; positivity))
  unfold scale
  field_simp
  nlinarith only [hs]

theorem of_sixth {B : ℝ} (hq : 0 < q) (hH : 0 < H) (hQ : H ≤ q)
    (he : 0 < e) (he' : e ≤ 1) (hL : 20 ≤ e*H) (hB : 0 ≤ B)
    (hs : (2:ℝ)^8 * 20^2 * 2^6 * B * q^4 < e^8 * H^6)
    (h : ∀ K : ℕ, (H:ℝ) / 2 ≤ K → (K:ℝ) ≤ 2 * H → ∀ x y,
      sixth c q K x y ≤ B * scale q K ^ 4 * q^2) (u v : ℕ) :
    |discrepancy c q H u v| ≤ e * scale q H := by
  let l := ⌊e*H/10⌋₊
  have hu : (l:ℝ) ≤ e*H/10 := Nat.floor_le (by positivity)
  have hl : e*H/20 ≤ (l:ℝ) := by
    have hi : e*H/10 < (l:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hu' : (l:ℝ) ≤ (H:ℝ)/2 := by
    linarith [mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α:=ℝ) H)]
  have hl' : l ≤ H := Nat.cast_le (α:=ℝ) |>.mp (by linarith)
  refine square_bound hq he.le hl' (hl'.trans hQ) hu ?_ u v
  intro K hk hk' x y
  have hi : (H:ℝ) / 2 ≤ K := by
    have h' := Nat.cast_le (α:=ℝ) |>.mpr hk
    rw [Nat.cast_sub hl'] at h'
    linarith
  have hj : (K:ℝ) ≤ 2 * H := by
    have h' := Nat.cast_le (α:=ℝ) |>.mpr hk'
    rw [Nat.cast_add] at h'
    linarith
  exact (h K hi hj x y).trans_lt (sixth_small hq hH he hj hl hB hs)

end BeyondBox.ModularMoment.Pair
