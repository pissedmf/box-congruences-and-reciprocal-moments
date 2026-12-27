module

public import BeyondBox.HyperCompletion.Lift

/-!
# The coset restriction and classical completion via Kloosterman sums
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Pairs.Size BeyondBox.Pairs.Targets
open scoped Classical

namespace BeyondBox.HyperCompletion

section

variable {d m : ℕ} [NeZero m]

/-- Kloosterman sum with one arithmetic progression restriction. -/
def restricted (w A B : ZMod m) (d : ℕ) : ℂ :=
  ∑ x : (ZMod m)ˣ, if d ∣ (w - (x : ZMod m)).val
    then char (A * (x : ZMod m) + B * (↑(x⁻¹) : ZMod m)) else 0

theorem restrict_zero (hd : d ∣ m) (x : ZMod m) :
    ZMod.castHom hd (ZMod d) x = 0 ↔ d ∣ x.val := by
  have he : (x.val : ZMod d) = ZMod.castHom hd (ZMod d) x := by
    rw [← map_natCast (ZMod.castHom hd (ZMod d)), ZMod.natCast_zmod_val]
  rw [← he, ZMod.natCast_eq_zero_iff]

theorem restricted_eq [NeZero d] (hd : d ∣ m) (w A B : ZMod m) :
    restricted w A B d = (∑ j : ZMod d, char (expand hd j * w) *
      kloosterman (A - expand hd j) B) / d := by
  unfold restricted kloosterman
  simp only [mul_sum]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun x _ => ?_
  let z := ZMod.castHom hd (ZMod d) (w - (x : ZMod m))
  have he (j : ZMod d) :
      char (expand hd j * w) *
        char ((A - expand hd j) * (x : ZMod m) + B * (↑(x⁻¹) : ZMod m)) =
        char (z*j) * char (A * (x : ZMod m) + B * (↑(x⁻¹) : ZMod m)) := by
    rw [mul_comm z j, show char (j*z) = char (expand hd j * (w - (x : ZMod m))) from
      (char_expand_mul hd _ _).symm, ← addition, ← addition]
    congr 1
    ring
  simp only [he, ← sum_mul, orthogonal, z, restrict_zero hd]
  split <;> simp [NeZero.ne (d : ℂ)]

theorem restricted_bound (hw : WeilEstermann) (hm : 1 < m) (hd : d ∣ m) (w A : ZMod m)
    (v : ℕ) {x : ZMod m} (hx : IsUnit x) :
    ‖restricted w A (x * (v : ZMod m)) d‖ ≤
      (m.divisors.card : ℝ) * Real.sqrt m * Real.sqrt (Nat.gcd v m) := by
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos m)).ne'⟩
  rw [restricted_eq hd, norm_div, Complex.norm_natCast,
    div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos d))]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, unit, one_mul]
  refine (sum_le_sum fun j _ => weil_second hw hm _ v hx).trans_eq ?_
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_comm]

variable {Q : ℕ}

/-- The restriction on X that encodes both the coset and the unit condition. -/
def selected (w A B : ZMod m) (Q : ℕ) : ℂ :=
  ∑ x ∈ (univ : Finset (ZMod m)ˣ).filter (fun (x : (ZMod m)ˣ) =>
      Nat.gcd m (w - (x : ZMod m)).val = m/Q),
    char (A * (x : ZMod m) + B * (↑(x⁻¹) : ZMod m))

theorem selected_eq (hd : Q ∣ m) (w A B : ZMod m) :
    selected w A B Q = ∑ e ∈ Q.divisors, (BeyondBox.Pairs.Hyperbola.mu e : ℂ) *
      restricted w A B (m / Q * e) := by
  unfold selected restricted
  simp only [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have h := BeyondBox.Pairs.Hyperbola.select (NeZero.pos m) (Nat.div_dvd_of_dvd hd)
    (w - (x : ZMod m)).val
  rw [complement hd] at h
  have hc := congrArg Complex.ofReal h
  simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero] at hc
  have he (e : ℕ) (z : ℂ) (p : Prop) [Decidable p] :
      (BeyondBox.Pairs.Hyperbola.mu e : ℂ) * (if p then z else 0) =
      (if p then (BeyondBox.Pairs.Hyperbola.mu e : ℂ) else 0) * z := by split <;> simp
  simp only [he, ← sum_mul, hc]
  simp only [ite_mul, one_mul, zero_mul, eq_comm]

theorem selected_bound (hw : WeilEstermann) (hm : 1 < m) (hd : Q ∣ m) (w A : ZMod m)
    (v : ℕ) {x : ZMod m} (hx : IsUnit x) :
    ‖selected w A (x * (v : ZMod m)) Q‖ ≤ (Q.divisors.card : ℝ) *
      ((m.divisors.card : ℝ) * Real.sqrt m * Real.sqrt (Nat.gcd v m)) := by
  rw [selected_eq hd]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun e he => ?_
  have hd' : m/Q*e ∣ m :=
    (mul_dvd_mul_left (m/Q) (Nat.dvd_of_mem_divisors he)).trans (by rw [Nat.div_mul_cancel hd])
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (BeyondBox.Pairs.Hyperbola.mu_le e)).trans
    (restricted_bound hw hm hd' w A v hx)

end

section

open ComplexConjugate

variable {Q m : ℕ} [NeZero Q] [NeZero m] {a : ℤ} {K : ℕ}

namespace Lift

variable {τ : ZMod Q} (L : Lift τ m)

/-- Phase after opening the two target sums. -/
def phase (u v : ℕ) (X Y : ZMod m) : ℂ :=
  char (X * (u : ZMod m) + Y * (v : ZMod m) - ((u : ZMod m) + (v : ZMod m)) * (L.w : ZMod m))

theorem open_F (K : ℕ) (b c : ZMod Q) :
    F K b * conj (F K c) =
      (∑ u ∈ segmentN K, ∑ v ∈ segmentN K, L.phase u v (L.X b) (L.Y c)) / (K : ℂ)^2 := by
  rw [F, F, progression, progression, map_div₀, map_sum, map_natCast, div_mul_div_comm,
    sq, sum_mul_sum]
  congr 1
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [phase, X, Y, show ((L.w : ZMod m) - expand L.dvd b) * (u : ZMod m) +
      ((L.w : ZMod m) + expand L.dvd c) * (v : ZMod m) -
      ((u : ZMod m) + (v : ZMod m)) * (L.w : ZMod m) =
      -(expand L.dvd b * (u : ZMod m)) + expand L.dvd c * (v : ZMod m) by ring,
    addition, char_neg, char_expand_mul, char_expand_mul, map_natCast, map_natCast,
    neg_mul, neg_mul, char_neg, char_neg, starRingEnd_self_apply]

theorem phase_sum (u v : ℕ) :
    (∑ p ∈ graph τ, L.phase u v (L.X p.1) (L.Y p.2)) =
      char (-(((u : ZMod m) + (v : ZMod m)) * (L.w : ZMod m))) *
        selected (L.w : ZMod m) (u : ZMod m) ((L.w : ZMod m)^2 * (v : ZMod m)) Q := by
  rw [L.graph_sum, selected, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [phase, ← addition]
  congr 1
  ring

include L in
theorem norm_graph (hw : WeilEstermann) (hm : 1 < m) (hK : 0 < K) :
    ‖∑ p ∈ graph τ, F K (p.1 : ZMod Q) * conj (F K (p.2 : ZMod Q))‖ ≤
      (Q.divisors.card : ℝ) * (m.divisors.card : ℝ)^2 * Real.sqrt m := by
  have step (u v : ℕ) :
      ‖∑ p ∈ graph τ, L.phase u v (L.X p.1) (L.Y p.2)‖ ≤
      (Q.divisors.card : ℝ) *
        ((m.divisors.card : ℝ)*Real.sqrt m*Real.sqrt (Nat.gcd v m)) := by
    rw [L.phase_sum, norm_mul, unit, one_mul]
    exact selected_bound hw hm L.dvd _ _ _ (L.w.isUnit.pow 2)
  simp_rw [L.open_F, ← sum_div, sum_comm (s := graph τ) (t := segmentN K)]
  rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun u _ => (norm_sum_le _ _).trans
    (sum_le_sum fun v _ => step u v)).trans ?_
  rw [sum_const, segment_card, nsmul_eq_mul, ← mul_sum, ← mul_sum]
  have h := sqrt_gcd_sum_bound m K
  calc
    _ ≤ (K : ℝ) * ((Q.divisors.card : ℝ) *
        ((m.divisors.card : ℝ)*Real.sqrt m*((m.divisors.card : ℝ)*K))) := by gcongr
    _ = _ := by ring

end Lift

/-- The pointwise completed estimate, before summation against the interval. -/
theorem R_weil (hw : WeilEstermann) (hQ : 1 < Q) (ha : IsCoprime a (Q : ℤ))
    (hK : 0 < K) (t : ZMod Q) :
    ‖R a K t‖ ≤ (Q : ℝ) * ((Q.divisors.card : ℝ) *
      ((Q * Nat.gcd t.val Q).divisors.card : ℝ)^2 *
      Real.sqrt (Q * Nat.gcd t.val Q : ℕ)) := by
  let m := Q * Nat.gcd t.val Q
  have hp : 0 < Nat.gcd t.val Q := Nat.gcd_pos_of_pos_right _ (NeZero.pos Q)
  have hm : 1 < m := hQ.trans_le (Nat.le_mul_of_pos_right Q hp)
  have : NeZero m := ⟨(zero_lt_one.trans hm).ne'⟩
  obtain ⟨L⟩ := lift_exists_at ha t (m := m) rfl
  rw [graph_formula ha, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (L.norm_graph hw hm hK) (Nat.cast_nonneg _)

end

end BeyondBox.HyperCompletion
