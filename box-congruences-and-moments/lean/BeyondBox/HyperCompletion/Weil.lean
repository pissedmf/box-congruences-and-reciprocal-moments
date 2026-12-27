module

public import BeyondBox.HyperCompletion.Progression
public import Mathlib.Data.ZMod.Units
public import BeyondBox.Hyperbola.Mass

/-!
# Fourier graph, zero mode and the classical pointwise bound
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Pairs.Size BeyondBox.Pairs.Targets
open scoped Classical

namespace BeyondBox.HyperCompletion

open ComplexConjugate

variable {Q : ℕ} [NeZero Q] {a : ℤ}

abbrev Pair (Q : ℕ) := (ZMod Q)ˣ × (ZMod Q)ˣ

/-- The graph in product form, with the two unit restrictions on the index type. -/
def graph (τ : ZMod Q) : Finset (Pair Q) :=
  univ.filter fun p => (p.2 : ZMod Q) - (p.1 : ZMod Q) =
    τ * (p.1 : ZMod Q) * (p.2 : ZMod Q)

theorem mem_graph (τ : ZMod Q) (p : Pair Q) :
    p ∈ graph τ ↔ (p.2 : ZMod Q) - (p.1 : ZMod Q) =
      τ * (p.1 : ZMod Q) * (p.2 : ZMod Q) := by simp [graph]

theorem graph_inverse (τ : ZMod Q) (b c : (ZMod Q)ˣ) :
    (b,c) ∈ graph τ ↔ (↑(b⁻¹) : ZMod Q) - (↑(c⁻¹) : ZMod Q) = τ := by
  rw [mem_graph]
  have h (x y : ZMod Q) : x = y ↔ x*(b : ZMod Q)*(c : ZMod Q) =
      y*(b : ZMod Q)*(c : ZMod Q) := by
    rw [c.isUnit.mul_left_inj, b.isUnit.mul_left_inj]
  rw [h ((↑(b⁻¹) : ZMod Q) - (↑(c⁻¹) : ZMod Q)) τ]
  have hb := b.inv_mul
  have hc := c.inv_mul
  rw [sub_mul, sub_mul, hb, one_mul, mul_right_comm (↑(c⁻¹) : ZMod Q), hc, one_mul]

private theorem graph_phase (ha : IsCoprime a (Q : ℤ)) (t : ZMod Q) (b c : (ZMod Q)ˣ) :
    -((a : ZMod Q)⁻¹ * (↑(b⁻¹) : ZMod Q)) + (a : ZMod Q)⁻¹ * (↑(c⁻¹) : ZMod Q) + t = 0 ↔
      (b,c) ∈ graph ((a : ZMod Q)*t) := by
  rw [graph_inverse]
  have hu := (ZMod.unitOfIsCoprime a ha).isUnit
  change IsUnit (a : ZMod Q) at hu
  rw [← hu.mul_right_inj, mul_zero, mul_add, mul_add, mul_neg, ← mul_assoc,
    ZMod.intCast_mul_inv_eq_one ha, one_mul, ← mul_assoc, ZMod.intCast_mul_inv_eq_one ha,
    one_mul]
  constructor <;> intro e <;> linear_combination -e

private theorem graph_cross (ha : IsCoprime a (Q : ℤ)) (K : ℕ) (t : ZMod Q)
    (b c : (ZMod Q)ˣ) :
    (∑ n : ZMod Q,
      (F K (b : ZMod Q) * char (-((a : ZMod Q)⁻¹*n*(↑(b⁻¹) : ZMod Q)))) *
      conj (F K (c : ZMod Q) * char (-((a : ZMod Q)⁻¹*n*(↑(c⁻¹) : ZMod Q)))) *
      char (t*n)) =
    if (b,c) ∈ graph ((a : ZMod Q)*t) then
      (Q : ℂ) * (F K (b : ZMod Q) * conj (F K (c : ZMod Q))) else 0 := by
  calc
    _ = (F K (b : ZMod Q) * conj (F K (c : ZMod Q))) *
        ∑ n : ZMod Q, char ((-((a : ZMod Q)⁻¹ * (↑(b⁻¹) : ZMod Q)) +
          (a : ZMod Q)⁻¹ * (↑(c⁻¹) : ZMod Q) + t)*n) := by
      rw [mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [map_mul (starRingEnd ℂ), ← char_neg, neg_neg]
      rw [show (-((a : ZMod Q)⁻¹ * (↑(b⁻¹) : ZMod Q)) +
          (a : ZMod Q)⁻¹ * (↑(c⁻¹) : ZMod Q) + t)*n =
          -((a : ZMod Q)⁻¹*n*(↑(b⁻¹) : ZMod Q)) +
          (a : ZMod Q)⁻¹*n*(↑(c⁻¹) : ZMod Q) + t*n by ring, addition, addition]
      ring
    _ = _ := by simp only [orthogonal, graph_phase ha]; split <;> ring

/-- Orthogonality, including all zero divisors among the completed data n. -/
theorem graph_formula (ha : IsCoprime a (Q : ℤ)) (K : ℕ) (t : ZMod Q) :
    R a K t = (Q : ℂ) * ∑ p ∈ graph ((a : ZMod Q)*t),
      F K (p.1 : ZMod Q) * conj (F K (p.2 : ZMod Q)) := by
  unfold R
  simp only [← Complex.mul_conj', C, map_sum, sum_mul_sum]
  simp only [sum_mul]
  simp_rw [sum_comm (s := (univ : Finset (ZMod Q))) (t := (univ : Finset (ZMod Q)ˣ))]
  rw [graph, sum_filter, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [graph_cross ha]
  simp only [mem_graph, mul_ite, mul_zero]

theorem R_zero (ha : IsCoprime a (Q : ℤ)) (K : ℕ) :
    R a K (0 : ZMod Q) = ↑((Q : ℝ) * ∑ b : (ZMod Q)ˣ, ‖F K (b : ZMod Q)‖^2) := by
  rw [graph_formula ha, graph, sum_filter, Fintype.sum_prod_type]
  simp only [mul_zero, zero_mul, sub_eq_zero, Units.val_inj, sum_ite_eq', mem_univ, ite_true,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum,
    Complex.ofReal_pow, ← Complex.mul_conj']

theorem F_energy (hQ : 1 < Q) {K : ℕ} (hK : 0 < K) :
    (∑ b : (ZMod Q)ˣ, ‖F K (b : ZMod Q)‖^2) ≤ (Q : ℝ) / K := by
  let f (b : (ZMod Q)ˣ) := -(b : ZMod Q)
  have hf : Function.Injective f := fun _ _ e => Units.ext (neg_injective e)
  have : Fact (1 < Q) := ⟨hQ⟩
  have hs : univ.image f ⊆ univ.erase 0 := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨neg_ne_zero.mpr b.ne_zero, mem_univ _⟩
  simp only [F, norm_div, Complex.norm_natCast, div_pow, ← sum_div]
  rw [div_le_iff₀ (by positivity)]
  have h := (sum_le_sum_of_subset_of_nonneg hs (f := fun t => ‖progression t K‖^2)
    (fun _ _ _ => sq_nonneg _)).trans (progression_energy Q K)
  rw [sum_image hf.injOn] at h
  refine h.trans ?_
  rw [show (Q : ℝ) / K * (K : ℝ)^2 = (Q : ℝ) * K by field_simp]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left _ _)) (Nat.cast_nonneg _)

theorem R_zero_le (hQ : 1 < Q) (ha : IsCoprime a (Q : ℤ)) {K : ℕ} (hK : 0 < K) :
    ‖R a K (0 : ZMod Q)‖ ≤ (Q : ℝ)^2 / K := by
  rw [R_zero ha, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    sq, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (F_energy hQ hK) (Nat.cast_nonneg _)

open BeyondBox.Pairs.Hyperbola

variable {K : ℕ}

/-- Removing a unit factor from a gcd of ordinary representatives. -/
theorem val_gcd_mul (u : ℕ) {x : ZMod Q} (hx : IsUnit x) :
    (x * (u : ZMod Q)).val.gcd Q = u.gcd Q := by
  have h : (x * (u : ZMod Q)).val ≡ x.val*u [MOD Q] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [h.gcd_eq]
  exact (ZMod.val_coe_unit_coprime hx.unit).gcd_mul_left_cancel _

theorem gcd_sum_bound (Q K : ℕ) [NeZero Q] :
    ∑ u ∈ segmentN K, (Q.gcd u : ℝ) ≤ (Q.divisors.card : ℝ) * K := by
  rw [gcd_sum (NeZero.pos Q), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d _ => ?_
  exact_mod_cast (Nat.mul_le_mul_left (K / d) (Nat.totient_le d)).trans
    (Nat.div_mul_le_self K d)

theorem sqrt_gcd_sum_bound (Q K : ℕ) [NeZero Q] :
    ∑ u ∈ segmentN K, Real.sqrt (Nat.gcd u Q) ≤ (Q.divisors.card : ℝ) * K := by
  refine le_trans (sum_le_sum fun u _ => ?_) (gcd_sum_bound Q K)
  rw [Nat.gcd_comm]
  have h : (1 : ℝ) ≤ Q.gcd u := Nat.one_le_cast.mpr (Nat.gcd_pos_of_pos_left u (NeZero.pos Q))
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans h, le_self_pow₀ h (by decide)⟩

theorem weil_second (hw : WeilEstermann) (hQ : 1 < Q) (A : ZMod Q) (v : ℕ)
    {x : ZMod Q} (hx : IsUnit x) :
    ‖kloosterman A (x*(v : ZMod Q))‖ ≤
      (Q.divisors.card : ℝ) * Real.sqrt Q * Real.sqrt (Nat.gcd v Q) := by
  refine (hw Q hQ A (x*(v : ZMod Q))).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
    (by positivity))
  rw [← val_gcd_mul v hx]
  apply Nat.cast_le.mpr
  refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (NeZero.pos Q)) (Nat.dvd_gcd ?_ ?_)
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  · exact Nat.gcd_dvd_right _ _

/-- Reindexing by inversion interchanges the two coefficients. -/
theorem kloosterman_swap (A B : ZMod Q) : kloosterman A B = kloosterman B A := by
  unfold kloosterman
  apply Fintype.sum_equiv (Equiv.inv _)
  intro x
  simp only [Equiv.inv_apply, inv_inv, add_comm]

theorem kernel_kloosterman (a : ℤ) (K : ℕ) (n : ZMod Q) :
    C a K n = (∑ u ∈ segmentN K,
      kloosterman (-((a : ZMod Q)⁻¹ * n)) ((-1 : ZMod Q) * (u : ZMod Q))) / K := by
  unfold C F progression
  simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [kloosterman_swap]
  unfold kloosterman
  refine sum_congr rfl fun b _ => ?_
  rw [← addition]
  congr 1
  ring

/-- The pointwise complete-sum bound used in the composite variance estimate. -/
theorem C_bound (hw : WeilEstermann) (hQ : 1 < Q) (a : ℤ) (hK : 0 < K) (n : ZMod Q) :
    ‖C a K n‖ ≤ (Q.divisors.card : ℝ)^2 * Real.sqrt Q := by
  rw [kernel_kloosterman, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun u _ => weil_second hw hQ _ u (isUnit_one.neg)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sqrt_gcd_sum_bound Q K) (by positivity)).trans_eq ?_
  ring

end BeyondBox.HyperCompletion
