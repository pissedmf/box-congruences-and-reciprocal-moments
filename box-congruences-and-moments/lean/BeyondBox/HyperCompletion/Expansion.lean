module

public import BeyondBox.HyperCompletion.Progression
public import BeyondBox.HyperCompletion.Expand

/-!
# Inversion of the complete bilinear character and the discrepancy expansion
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Pairs.Size BeyondBox.Pairs.Targets
open scoped Classical

namespace BeyondBox.HyperCompletion

variable {Q : ℕ} [NeZero Q] {a : ℤ}

omit [NeZero Q] in
private theorem constraint (ha : IsCoprime a (Q : ℤ)) (b : (ZMod Q)ˣ) (y h : ZMod Q) :
    -((a : ZMod Q)⁻¹ * h * (↑(b⁻¹) : ZMod Q)) + y = 0 ↔
      h = (a : ZMod Q) * (b : ZMod Q) * y := by
  have hi := ZMod.intCast_mul_inv_eq_one ha
  have hb := b.mul_inv
  constructor
  · intro e
    have ey : y = (a : ZMod Q)⁻¹ * h * (↑(b⁻¹) : ZMod Q) := by
      linear_combination e
    rw [ey]
    calc
      h = ((a : ZMod Q) * (a : ZMod Q)⁻¹) * ((b : ZMod Q) * (↑(b⁻¹) : ZMod Q)) * h := by
        rw [hi, hb, one_mul, one_mul]
      _ = _ := by ring
  · rintro rfl
    calc
      _ = -(((a : ZMod Q) * (a : ZMod Q)⁻¹) * ((b : ZMod Q) * (↑(b⁻¹) : ZMod Q)) * y) + y := by ring
      _ = _ := by rw [hi, hb, one_mul, one_mul, neg_add_cancel]

/-- The inversion formula for a complete bilinear character. -/
theorem bilinear (ha : IsCoprime a (Q : ℤ)) (b : (ZMod Q)ˣ) (x y : ZMod Q) :
    (∑ h : ZMod Q, ∑ k : ZMod Q,
      char (-((a : ZMod Q)⁻¹ * (h*k) * (↑(b⁻¹) : ZMod Q))) * char (h*x + k*y)) =
    (Q : ℂ) * char ((a : ZMod Q) * (b : ZMod Q) * x * y) := by
  have step (h : ZMod Q) :
      (∑ k : ZMod Q, char (-((a : ZMod Q)⁻¹ * (h*k) * (↑(b⁻¹) : ZMod Q))) *
        char (h*x + k*y)) =
      if h = (a : ZMod Q) * (b : ZMod Q) * y then char (h*x) * Q else 0 := by
    calc
      _ = char (h*x) * ∑ k : ZMod Q,
          char ((-((a : ZMod Q)⁻¹*h*(↑(b⁻¹) : ZMod Q)) + y) * k) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [← addition, ← addition]
        congr 1
        ring
      _ = _ := by simp only [orthogonal, constraint ha b, mul_ite, mul_zero]
  simp only [step, sum_ite_eq', mem_univ, ite_true]
  rw [mul_comm _ (Q : ℂ)]
  congr 2
  ring

/-- Forward transform, with the negative Fourier sign on the two sides. -/
theorem complete_bilinear (ha : IsCoprime a (Q : ℤ)) (b : (ZMod Q)ˣ) (h k : ZMod Q) :
    (∑ u : ZMod Q, ∑ v : ZMod Q, char ((a : ZMod Q)*(b : ZMod Q)*u*v - h*u - k*v)) =
      (Q : ℂ) * char (-((a : ZMod Q)⁻¹*(h*k)*(↑(b⁻¹) : ZMod Q))) := by
  let z := (a : ZMod Q)⁻¹*k*(↑(b⁻¹) : ZMod Q)
  have eq (u : ZMod Q) : (a : ZMod Q)*(b : ZMod Q)*u - k = 0 ↔ u = z := by
    rw [sub_eq_zero, eq_comm, ← constraint ha b u k]
    unfold z
    constructor <;> intro he <;> linear_combination he
  have phase (u v : ZMod Q) : char ((a : ZMod Q)*(b : ZMod Q)*u*v - h*u - k*v) =
      char (-(h*u)) * char (((a : ZMod Q)*(b : ZMod Q)*u-k)*v) := by
    rw [← addition]
    congr 1
    ring
  simp only [phase, ← mul_sum, orthogonal, eq, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [mul_comm _ (Q : ℂ)]
  unfold z
  congr 2
  ring

/-- Single character formula after averaging the target. -/
theorem completed_product (ha : IsCoprime a (Q : ℤ)) (K : ℕ) (x y : ZMod Q) :
    (∑ h : ZMod Q, ∑ k : ZMod Q, C a K (h*k) * char (h*x + k*y)) =
      (Q : ℂ) * ∑ b : (ZMod Q)ˣ, F K (b : ZMod Q) *
        char ((b : ZMod Q) * ((a : ZMod Q) * x * y)) := by
  simp only [C, sum_mul]
  simp_rw [sum_comm (s := (univ : Finset (ZMod Q))) (t := (univ : Finset (ZMod Q)ˣ))]
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [mul_assoc (F K _), ← mul_sum]
  rw [bilinear ha]
  rw [show (a : ZMod Q) * (b : ZMod Q) * x * y = (b : ZMod Q) * ((a : ZMod Q) * x * y) by ring]
  ring

/-- A side sum is the Fourier transform of a translated list of integers. -/
private theorem translated (H : ℕ) (h k x y : ZMod Q) (z : ℂ) :
    progression h H * progression k H * z * char (h*x + k*y) =
      ∑ u ∈ segmentN H, ∑ v ∈ segmentN H, z * char (h*(x+(u : ZMod Q)) + k*(y+(v : ZMod Q))) := by
  unfold progression
  rw [sum_mul]
  simp only [sum_mul, mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [show h*(x+(u : ZMod Q)) + k*(y+(v : ZMod Q)) =
    h*(u : ZMod Q) + k*(v : ZMod Q) + (h*x+k*y) by ring]
  simp only [addition]
  ring

theorem Dstar_eq (q : ℕ) (ha : IsCoprime a (Q : ℤ)) (H K : ℕ) (x y : ZMod Q) :
    Dstar q a H K x y =
      (∑ u ∈ segmentN H, ∑ v ∈ segmentN H, ∑ b : (ZMod Q)ˣ, F K (b : ZMod Q) *
        char ((b : ZMod Q) * ((a : ZMod Q) * (x+(u : ZMod Q)) * (y+(v : ZMod Q))))) / q := by
  unfold Dstar
  simp only [translated]
  simp_rw [sum_comm (s := (univ : Finset (ZMod Q))) (t := segmentN H)]
  simp only [completed_product ha, ← mul_sum]
  rw [mul_comm (q : ℂ), mul_div_mul_left _ _ (NeZero.ne (Q : ℂ))]

variable {q : ℕ} [NeZero q] {K : ℕ}

theorem F_expand (h : Q ∣ q) (K : ℕ) (b : ZMod Q) : F K (expand h b) = F K b := by
  unfold F progression
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [neg_mul, neg_mul, char_neg, char_neg, char_expand_mul, map_natCast]

theorem target_expansion (K : ℕ) (z : ZMod q) :
    (↑((∑ r ∈ segmentN K, if z = (r : ZMod q) then (1 : ℝ) else 0) / K) : ℂ) =
      (∑ t : ZMod q, F K t * char (t*z)) / q := by
  have step (t : ZMod q) :
      F K t * char (t*z) = (∑ r ∈ segmentN K, char ((z - (r : ZMod q)) * t)) / K := by
    rw [F, progression, div_mul_eq_mul_div, sum_mul]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [← addition]
    congr 1
    ring
  simp only [step, ← sum_div]
  rw [sum_comm]
  simp only [orthogonal, sub_eq_zero, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one]
  conv_rhs => rw [div_right_comm, sum_div]
  congr 1
  exact sum_congr rfl fun r _ => by split <;> simp [NeZero.ne (q : ℂ)]

theorem discrepancy_nonzero (a : ℤ) (H : ℕ) (hK : 0 < K) (x y : ZMod q) :
    (disc a H K x y : ℂ) =
      (∑ t ∈ (univ : Finset (ZMod q)).erase 0, ∑ u ∈ segmentN H, ∑ v ∈ segmentN H,
        F K t * char (t * ((a : ZMod q) * (x+(u : ZMod q)) * (y+(v : ZMod q))))) / q := by
  have h0 : F K (0 : ZMod q) = 1 := by
    rw [F, neg_zero, progression_zero, div_self (by positivity)]
  unfold disc avg
  simp_rw [sum_comm (s := segmentN K) (t := segmentN H)]
  rw [Complex.ofReal_sub]
  simp only [sum_div (s := segmentN H), Complex.ofReal_sum]
  simp_rw [target_expansion, ← sum_div, sum_comm (s := segmentN H) (t := (univ : Finset (ZMod q)))]
  simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod q))]
  simp only [h0, zero_mul, at_zero, sum_const, segment_card, nsmul_eq_mul, mul_one]
  ring

/-- Discrepancy as a sum over nonconstant reduced additive frequencies. -/
theorem discrepancy_expansion (_hq : 1 < q) (ha : IsCoprime a (q : ℤ)) (H : ℕ)
    (hK : 0 < K) (x y : ZMod q) :
    (disc a H K x y : ℂ) = ∑ d : ↥(conductors q), part a H K x y d := by
  rw [discrepancy_nonzero a H hK, sum_conductors, sum_div]
  refine sum_congr rfl fun d _ => ?_
  have hd := conductor_dvd d
  have hda : IsCoprime a (d.val : ℤ) :=
    ha.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr hd)
  rw [part, Dstar_eq q hda]
  simp_rw [sum_comm (s := (univ : Finset (ZMod d.val)ˣ)) (t := segmentN H)]
  simp only [F_expand, char_expand_mul, map_mul, map_add, map_natCast, map_intCast]

end BeyondBox.HyperCompletion
