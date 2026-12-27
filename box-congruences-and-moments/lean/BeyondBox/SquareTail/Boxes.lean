module

public import BeyondBox.SquareTail.Fibres
public import BeyondBox.SquareTail.Selection

/-!
# Bounds for the three levels of the tree and their differences
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareTail

open Real

variable {H κ δ σ C T : ℝ} {A : Finset Site}

/-- The q-choices are counted separately before erasing a witness.
Separate roots need not define disjoint sets of V for different q. -/
theorem long_fibre {d u : ℤ} (hH : 1 ≤ H) (hC : 1 ≤ C)
    (hσ : 5 ≤ H^σ) (V : Finset ℤ)
    (h : ∀ v ∈ V, ∃ q, Conditions H κ δ σ C q (d,u,v)) :
    (V.card:ℝ) ≤ (C * H^(fibreExponent κ)) * fibreConstant C := by
  let f (v : ℤ) := if hv : v ∈ V then (h v hv).choose else 1
  have hf (v) (hv : v ∈ V) : Conditions H κ δ σ C (f v) (d,u,v) := by
    rw [show f v = (h v hv).choose by simp [f,hv]]
    exact (h v hv).choose_spec
  let Q := Icc (1 : ℕ) ⌊C*H^κ⌋₊
  have h₀ : 0 < H := by linarith
  have hc : 0 < C := by linarith
  have hQ : (Q.card:ℝ) ≤ C*H^κ := by
    rw [show Q.card = ⌊C*H^κ⌋₊ by simp [Q, Nat.card_Icc]]
    exact Nat.floor_le (by positivity)
  refine le_trans (count_by_targets V f Q ?_ (Nat.cast_nonneg (fibreSize H κ C)) ?_) ?_
  · intro v hv
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hf v hv).squarefree.ne_zero,
      Nat.le_floor (hf v hv).upper⟩
  · intro q _
    refine Nat.cast_le.mpr (fixed_fibre (d := d) (u := u) (q := q) (δ := δ) (κ := κ) hH hC hσ _ ?_)
    intro v hv
    obtain ⟨hv',he⟩ := mem_filter.mp hv
    rw [← he]
    exact hf v hv'
  · refine le_trans (mul_le_mul hQ (fibre_size_le hH hC κ) (Nat.cast_nonneg _) (by positivity)) ?_
    have hpow : H^κ * H^(fibreExponent κ - κ) = H^(fibreExponent κ) := by
      rw [← rpow_add h₀, show κ + (fibreExponent κ-κ) = fibreExponent κ by ring]
    exact le_of_eq (by rw [← hpow]; ring)

theorem short_fibre {D : Finset ℤ} (hH : 1 ≤ H) (hC : 1 ≤ C)
    (hT : 2*C+1 ≤ T) (h : ∀ d ∈ D, (d.natAbs : ℝ) ≤ C*H) :
    (D.card:ℝ) ≤ H*T := by
  have hx : 0 < H := by linarith
  have hc : 0 < C := by linarith
  have hsub : D ⊆ window ⌊C*H⌋₊ := by
    intro d hd
    have h' : d.natAbs ≤ ⌊C*H⌋₊ := Nat.le_floor (h d hd)
    have hh : |d| ≤ (⌊C*H⌋₊ : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h'
    exact mem_Icc.mpr (abs_le.mp hh)
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [window_card]
  push_cast
  linarith [Nat.floor_le (show 0 ≤ C*H by positivity),mul_le_mul_of_nonneg_left hT hx.le]

theorem box_caps (hH : 1 ≤ H) (hC : 1 ≤ C)
    (hσ : 5 ≤ H^σ) (hT : 2*C+1 ≤ T) (hL : C * fibreConstant C ≤ T)
    (h : ∀ x ∈ A, ∃ q, Conditions H κ δ σ C q x) :
    Caps A (H*T) (H*T) (H^(fibreExponent κ)*T) := by
  have h₀ : 0 < H := by linarith
  constructor
  · apply short_fibre hH hC hT
    intro d hd
    obtain ⟨u,v,hx⟩ := mem_roots.mp hd
    exact (h _ hx).choose_spec.d_bound
  · intro d _
    apply short_fibre hH hC hT
    intro u hu
    obtain ⟨v,hx⟩ := mem_mids.mp hu
    exact (h _ hx).choose_spec.u_bound
  · intro d _ u _
    refine (long_fibre (d := d) (u := u) (δ := δ) (κ := κ) hH hC hσ _
      (fun v hv => h _ (mem_tips.mp hv))).trans ?_
    rw [mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left hL (by positivity)

theorem coordinate_bound {x : Site} {q : ℕ} (hH : 1 ≤ H) (hC : 1 ≤ C)
    (h : Conditions H κ δ σ C q x) (j : Axis) :
    ((coord x j).natAbs:ℝ) ≤ C*H^3 := by
  have he : H ≤ H^3 := by
    simpa using pow_le_pow_right₀ hH (show 1 ≤ (3:ℕ) by decide)
  have hu := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ C)
  cases j
  · exact h.d_bound.trans hu
  · exact h.u_bound.trans hu
  · exact h.v_bound

theorem small_logs (hH : 1 ≤ H) (hC : 1 ≤ C) (hT : log (2*C) + 10 * log H ≤ T)
    (h : ∀ x ∈ A, ∃ q, Conditions H κ δ σ C q x) : SmallLogs A T := by
  have h₀ : 0 < H := by linarith
  have hc : 0 < C := by linarith
  constructor
  · intro x hx
    obtain ⟨q,hs⟩ := h _ hx
    refine ⟨hs.nonzero, (log_le_log (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hs.nonzero))
      hs.size).trans ?_⟩
    rw [log_mul hc.ne' (by positivity), log_pow]
    push_cast
    linarith [log_le_log hc (by linarith : C ≤ 2*C)]
  · intro x hx y hy j hne
    have hd := Int.natAbs_sub_le (coord y j) (coord x j)
    have hs : ((coord y j - coord x j).natAbs : ℝ) ≤ 2*C*H^3 := by
      refine (Nat.cast_le.mpr hd).trans ?_
      rw [Nat.cast_add]
      linarith [coordinate_bound hH hC (h _ hx).choose_spec j,
        coordinate_bound hH hC (h _ hy).choose_spec j]
    refine (log_le_log (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))) hs).trans ?_
    rw [log_mul (by positivity) (by positivity), log_pow]
    push_cast
    linarith [log_nonneg hH]

end BeyondBox.SquareTail
