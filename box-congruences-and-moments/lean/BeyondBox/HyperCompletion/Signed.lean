module

public import BeyondBox.HyperCompletion.Lift
public import BeyondBox.HyperCompletion.Layers

/-!
# Signed prefixes and completion under the box hypothesis
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Pairs.Size BeyondBox.Pairs.Targets
open scoped Classical

namespace BeyondBox.HyperCompletion

section

variable {Q m : ℕ} [NeZero Q] [NeZero m] {τ : ZMod Q}

namespace Lift

variable (L : Lift τ m)

/-- The endpoint before the first integer of the enclosing interval. -/
def start (s : Bool) (U : ℕ) : ZMod m :=
  if s then (L.w : ZMod m) else (L.w : ZMod m) - (↑(m/Q*U) : ZMod m) - 1

def displacement (s : Bool) (U : ℕ) (b : ZMod Q) : ℕ :=
  if s then m/Q*b.val else m/Q*U + 1 - m/Q*(-b).val

include L in
theorem disp_mem (s : Bool) (U : ℕ) (b : ZMod Q) (hb : b ≠ 0) (hu : index s b ≤ U) :
    displacement (m := m) s U b ∈ segmentN (m/Q*U) := by
  have hp := index_pos L.dvd
  have h₁ := Nat.mul_pos hp (mem_Icc.mp (index_mem hb s)).1
  have h₂ := Nat.mul_le_mul_left (m/Q) hu
  cases s <;> simp only [displacement, index, segmentN, mem_Icc,
    Bool.false_eq_true, ite_false, ite_true] at h₁ h₂ ⊢ <;> omega

theorem Y_disp (s : Bool) (U : ℕ) (b : ZMod Q) (hu : index s b ≤ U) :
    L.start s U + (displacement (m := m) s U b : ZMod m) = L.Y b := by
  cases s
  · have he : m/Q*(-b).val ≤ m/Q*U + 1 :=
      (Nat.mul_le_mul_left (m/Q) hu).trans (Nat.le_succ _)
    simp only [start, displacement, Bool.false_eq_true, ite_false, Nat.cast_sub he, Nat.cast_add,
      Nat.cast_one]
    have hn : (↑(m/Q*(-b).val) : ZMod m) = -expand L.dvd b := by
      have h := expand_sub L.dvd 0 b
      rw [expand_zero, zero_sub, zero_sub] at h
      rw [← h, expand, Nat.cast_mul]
    rw [hn, Y]
    ring
  · simp [start, displacement, Y, expand]

theorem X_disp (s : Bool) (U : ℕ) (b : ZMod Q) (hu : index s (-b) ≤ U) :
    L.start s U + (displacement (m := m) s U (-b) : ZMod m) = L.X b := by
  rw [L.Y_disp s U _ hu, Y, X]
  have h := expand_sub L.dvd 0 b
  rw [expand_zero, zero_sub, zero_sub] at h
  rw [h, sub_eq_add_neg]

def leftIndex (s : Bool) (p : Pair Q) := index s (-(p.1 : ZMod Q))

def rightIndex (s : Bool) (p : Pair Q) := index s (p.2 : ZMod Q)

include L in
theorem signed_count {B : ℕ → ℝ} (hB : BoxBound B) (hQ : 1 < Q)
    (s t : Bool) {U V : ℕ} (hu : U ≤ Q) (hv : V ≤ Q) :
    (((graph τ).filter fun p => leftIndex s p ≤ U ∧ rightIndex t p ≤ V).card : ℝ) ≤
      B m * (1 + (↑(m/Q*U) : ℝ) * (↑(m/Q*V) : ℝ) / m) := by
  have : Fact (1 < Q) := ⟨hQ⟩
  have hm := hQ.trans_le (Nat.le_of_dvd (NeZero.pos m) L.dvd)
  have hU := (Nat.mul_le_mul_left (m/Q) hu).trans_eq (Nat.div_mul_cancel L.dvd)
  have hV := (Nat.mul_le_mul_left (m/Q) hv).trans_eq (Nat.div_mul_cancel L.dvd)
  refine le_trans ?_ (hB m hm ((L.w : ZMod m)^2) (L.start s U) (L.start t V)
    (L.w.isUnit.pow 2) _ _ hU hV)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun p =>
    (displacement (m := m) s U (-(p.1 : ZMod Q)), displacement (m := m) t V (p.2 : ZMod Q)))
  · intro p hp
    obtain ⟨hg, h₁, h₂⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_product.mpr
      ⟨L.disp_mem s U _ (neg_ne_zero.mpr p.1.ne_zero) h₁,
       L.disp_mem t V _ p.2.ne_zero h₂⟩, ?_⟩
    dsimp only
    rw [L.X_disp s U _ h₁, L.Y_disp t V _ h₂]
    exact (L.graph_iff p).mp hg
  · intro p hp r hr he
    obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hp
    obtain ⟨_, h₃, h₄⟩ := mem_filter.mp hr
    apply Prod.ext
    · apply Units.ext
      apply L.X_injective
      rw [← L.X_disp s U _ h₁, ← L.X_disp s U _ h₃, (Prod.mk.inj he).1]
    · apply Units.ext
      apply L.Y_injective
      rw [← L.Y_disp t V _ h₂, ← L.Y_disp t V _ h₄, (Prod.mk.inj he).2]

end Lift

end

section

open ComplexConjugate

variable {Q m : ℕ} [NeZero Q] [NeZero m] {τ : ZMod Q} {B : ℕ → ℝ} {K : ℕ}

namespace Lift

variable (L : Lift τ m)

include L in
/-- A fixed choice of signs, with all possible prefix lengths combined. -/
theorem signed_majorant (hB : BoxBound B) (hBm : 0 ≤ B m) (hQ : 1 < Q)
    (s t : Bool) (K : ℕ) :
    (∑ p ∈ graph τ, majorant Q K (leftIndex s p) * majorant Q K (rightIndex t p)) ≤
      B m * (1 + ((m / Q : ℕ) : ℝ) * Q / K^2 * (2 * Real.log (1 + Q))^2) := by
  have : Fact (1 < Q) := ⟨hQ⟩
  let D := B m * ((m/Q : ℕ) : ℝ)^2 / m
  have hD : 0 ≤ D := by unfold D; positivity
  have hb (u : ℕ) (hu : u ∈ segmentN Q) (v : ℕ) (hv : v ∈ segmentN Q) :
      (((graph τ).filter fun p => leftIndex s p ≤ u ∧ rightIndex t p ≤ v).card : ℝ) ≤
        B m + D*u*v := by
    refine (L.signed_count hB hQ s t (mem_Icc.mp hu).2 (mem_Icc.mp hv).2).trans_eq ?_
    unfold D
    simp only [Nat.cast_mul]
    ring
  refine (layer_bound (graph τ) (leftIndex s) (rightIndex t) (zero_lt_one.trans hQ)
    (fun p _ => index_mem (neg_ne_zero.mpr p.1.ne_zero) _)
    (fun p _ => index_mem p.2.ne_zero _) (f := majorant Q K)
    (fun u _ => majorant_nonneg _ _ u)
    (fun u hu => majorant_mono Q K (mem_Icc.mp hu).1) hb).trans ?_
  have hu : majorant Q K 1 ≤ 1 := min_le_left _ _
  have h₀ : 0 ≤ ∑ j ∈ segmentN Q, majorant Q K j :=
    sum_nonneg fun _ _ => majorant_nonneg _ _ _
  calc
    _ ≤ B m * 1^2 + D * ((Q : ℝ) / K * (2 * Real.log (1 + Q)))^2 := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (majorant_nonneg _ _ _) hu 2) hBm)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ (majorant_sum _ _) 2) hD)
    _ = _ := by
      unfold D
      rw [Nat.cast_div_charZero L.dvd]
      by_cases hK : K = 0
      · simp [hK]
      field_simp

include L in
theorem norm_graph_BH (hB : BoxBound B) (hBm : 0 ≤ B m) (hQ : 1 < Q) (hK : 0 < K) :
    ‖∑ p ∈ graph τ, F K (p.1 : ZMod Q) * conj (F K (p.2 : ZMod Q))‖ ≤
      4 * (B m * (1 + ((m / Q : ℕ) : ℝ) * Q / K^2 * (2 * Real.log (1 + Q))^2)) := by
  have : Fact (1 < Q) := ⟨hQ⟩
  let f (s : Bool) (p : Pair Q) := majorant Q K (leftIndex s p)
  let g (t : Bool) (p : Pair Q) := majorant Q K (rightIndex t p)
  have h₁ (p : Pair Q) : ‖F K (p.1 : ZMod Q)‖ ≤ f false p + f true p := by
    simpa only [f, leftIndex, index, Bool.false_eq_true, ite_false, ite_true, neg_neg] using
      (F_majorant p.1.ne_zero hK)
  have h₂ (p : Pair Q) : ‖F K (p.2 : ZMod Q)‖ ≤ g true p + g false p :=
    F_majorant p.2.ne_zero hK
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, RCLike.norm_conj]
  refine (sum_le_sum fun p _ => mul_le_mul (h₁ p) (h₂ p) (norm_nonneg _)
    ((norm_nonneg _).trans (h₁ p))).trans ?_
  simp only [add_mul, mul_add, sum_add_distrib, f, g]
  linarith [L.signed_majorant hB hBm hQ false false K,
    L.signed_majorant hB hBm hQ false true K, L.signed_majorant hB hBm hQ true false K,
    L.signed_majorant hB hBm hQ true true K]

end Lift

theorem R_BH (hB : BoxBound B) (hL : Subpower B) (hQ : 1 < Q)
    {a : ℤ} (ha : IsCoprime a (Q : ℤ)) (hK : 0 < K) (t : ZMod Q) :
    ‖R a K t‖ ≤ (Q : ℝ) * (4 * (B (Q*Nat.gcd t.val Q) *
      (1 + (Nat.gcd t.val Q : ℝ) * Q / K^2 * (2 * Real.log (1 + Q))^2))) := by
  let m := Q * Nat.gcd t.val Q
  have hp : 0 < Nat.gcd t.val Q := Nat.gcd_pos_of_pos_right _ (NeZero.pos Q)
  have hm : 1 < m := hQ.trans_le (Nat.le_mul_of_pos_right Q hp)
  have : NeZero m := ⟨(zero_lt_one.trans hm).ne'⟩
  obtain ⟨L⟩ := lift_exists_at ha t (m := m) rfl
  have h := L.norm_graph_BH hB (zero_le_one.trans (hL.1 m hm.le)) hQ hK
  rw [show m/Q = Nat.gcd t.val Q by exact Nat.mul_div_cancel_left _ (NeZero.pos Q)] at h
  rw [graph_formula ha, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

end

end BeyondBox.HyperCompletion
