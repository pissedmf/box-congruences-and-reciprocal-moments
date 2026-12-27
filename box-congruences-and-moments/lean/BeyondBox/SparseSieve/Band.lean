module

public import BeyondBox.SparseSieve.Powers
public import BeyondBox.SparseSieve.Grid

/-!
# Power ranges for the denominator and the rectangle
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real Filter

def width (L x : ℝ) := ⌊x * mag L 20⌋₊

theorem width_upper {L x : ℝ} (hx : 0 < x) (hu : x ≤ 2) :
    (width L x : ℝ) ≤ 2 * mag L 20 :=
  (Nat.floor_le (mul_nonneg hx.le (mag_pos _ _).le)).trans
    (mul_le_mul_of_nonneg_right hu (mag_pos _ _).le)

theorem scaled_absorb {a b ε : ℝ} (C : ℝ) (he : 0 < ε) (h : a < b) :
    ∀ᶠ L : ℝ in atTop, C * mag L a ≤ ε * mag L b := by
  filter_upwards [mag_absorb (C/ε) h] with L hL
  rwa [div_mul_eq_mul_div,div_le_iff₀' he] at hL

theorem width_lower {x : ℝ} (hx : 0 < x) :
    ∀ᶠ L : ℝ in atTop, mag L 19.97 ≤ width L x := by
  filter_upwards [scaled_absorb 2 hx (show (19.97:ℝ)<20 by norm_num),
    eventually_gt_atTop (0:ℝ)] with L h hL
  have he := Nat.lt_floor_add_one (x*mag L 20)
  unfold width
  linarith [mag_one hL (by norm_num : (0:ℝ)<19.97)]

structure Shape (L x y : ℝ) (q : ℕ) : Prop where
  pos : 0 < L
  roomy : 2*mag L 20 ≤ mag L 21
  xlo : 0 < x
  xhi : x ≤ 2
  ylo : 0 < y
  yhi : y ≤ 2
  mlo : mag L 19.97 ≤ width L x
  nlo : mag L 19.97 ≤ width L y
  qlo : mag L 39.9 ≤ q
  qhi : (q:ℝ) ≤ mag L 39.91
  rf : rough (mag L 7.48) q

variable {L s c x y : ℝ} {q : ℕ}

theorem Shape.qgt (h : Shape L x y q) : 1 < q :=
  by exact_mod_cast ((mag_one h.pos (by norm_num : (0:ℝ)<39.9)).trans_le h.qlo)

theorem Shape.left (h : Shape L x y q) :
    (width L x:ℝ) ≤ 2 * mag L 20 := width_upper h.xlo h.xhi

theorem Shape.right (h : Shape L x y q) :
    (width L y:ℝ) ≤ 2 * mag L 20 := width_upper h.ylo h.yhi

theorem Shape.volume_upper (h : Shape L x y q) :
    (width L x:ℝ) * width L y ≤ 4*mag L 40 := by
  refine le_trans (mul_le_mul h.left h.right (by positivity)
    (mul_nonneg (by norm_num) (mag_pos _ _).le)) ?_
  rw [show mag L 40 = mag L 20 * mag L 20 by rw [mag_mul]; norm_num]
  exact le_of_eq (by ring)

theorem Shape.product (h : Shape L x y q) :
    q ≤ width L x * width L y := by
  have hv := mul_le_mul h.mlo h.nlo (mag_pos _ _).le (by positivity)
  rw [mag_mul] at hv
  exact_mod_cast (h.qhi.trans ((mag_mono h.pos.le (by norm_num)).trans hv) :
    (q:ℝ) ≤ width L x * (width L y:ℝ))

theorem Shape.aspect (h : Shape L x y q) :
    (width L x:ℝ) * width L y / q ≤ 4 * mag L 0.1 := by
  have hp := mag_pos L 40
  refine le_trans (div_le_div_of_nonneg_right h.volume_upper (Nat.cast_nonneg q)) ?_
  refine le_trans (div_le_div_of_nonneg_left (by positivity) (mag_pos _ _) h.qlo) ?_
  rw [mul_div_assoc,mag_div]
  norm_num

theorem Shape.floor_error (h : Shape L x y q) :
    |(width L x:ℝ)*width L y - x*y*mag L 40| ≤ 4*mag L 20 := by
  have hp := mag_pos L 20
  have hu := h.xlo
  have hv := h.ylo
  have hm : (width L x:ℝ) ≤ x*mag L 20 := Nat.floor_le (by positivity)
  have hn : (width L y:ℝ) ≤ y*mag L 20 := Nat.floor_le (by positivity)
  have he : x*y*mag L 40 = x*mag L 20*(y*mag L 20) := by
    rw [show mag L 40 = mag L 20 * mag L 20 by rw [mag_mul]; norm_num]
    ring
  rw [he,abs_le]
  constructor
  · have h₁ : x*mag L 20 ≤ width L x + (1:ℝ) := (Nat.lt_floor_add_one _).le
    have h₂ : y*mag L 20 ≤ width L y + (1:ℝ) := (Nat.lt_floor_add_one _).le
    have h₃ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ y*mag L 20)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (width L x))
    linarith [h.left,mul_le_mul_of_nonneg_right h.yhi hp.le]
  · exact (sub_nonpos.mpr (mul_le_mul hm hn (by positivity) (by positivity))).trans
      (by positivity)

theorem sieve_size {L : ℝ} {q₀ q₁ : ℕ}
    (h : (q₀:ℝ) ≤ mag L 31.001) (h' : (q₁:ℝ) ≤ mag L 31.001)
    (hu : 4*mag L 39.901 ≤ mag L 39.91) {x : Point} (hx : x ∈ grid (mag L 8.9)) :
    (form q₀ q₁ x:ℝ) ≤ mag L 39.91 := by
  obtain ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩ := (mem_grid (mag_pos _ _).le).mp hx
  have hm := mag_pos L 8.9
  rw [form]
  push_cast
  refine le_trans (add_le_add (mul_le_mul h₁ h (by positivity) (by positivity))
    (mul_le_mul h₂ h' (by positivity) (by positivity))) ?_
  rw [mul_assoc,mag_mul,show (8.9:ℝ)+31.001=39.901 by norm_num]
  linarith

end BeyondBox.SparseSieve
