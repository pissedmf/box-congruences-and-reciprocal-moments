module

public import BeyondBox.HyperTranslate.RowBlock

/-!
# Arithmetic of the row variance and the large-frequency saving
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open HyperCompletion

/-- The two weighted inequalities used to price a block. -/
def Gain (Q H X : ℕ) (r : ℝ) : Prop :=
  (X:ℝ)*window Q H X^2 ≤ r*H*Q ∧ window Q H X^2 ≤ r*H^2

theorem gain_uniform {X : ℕ} (hx : 0 < X) (Q H : ℕ) : Gain Q H X 2 := by
  have hu : window Q H X ≤ H := (window_le _ _ _).trans (Nat.cast_le.mpr (min_le_left _ _))
  constructor
  · refine (weight_window_sq hx Q H).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left H Q)) (by norm_num))
      (by positivity)
  · exact (pow_le_pow_left₀ (window_nonneg _ _ _) hu 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))

theorem gain_large {H X : ℕ} (hx : 0 < X) (hh : 0 < H) (Q : ℕ) :
    Gain Q H X (4*Q/((X:ℝ)*H)) := by
  have hu : window Q H X ≤ H := (window_le _ _ _).trans (Nat.cast_le.mpr (min_le_left _ _))
  have hw := window_nonneg Q H X
  have hv := weight_window hx Q H
  constructor
  · have ht := pow_le_pow_left₀ (by positivity) hv 2
    rw [mul_pow] at ht
    field_simp
    linarith
  · have ht := mul_le_mul hv hu hw (by positivity)
    field_simp
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) Q) (Nat.cast_nonneg (α:=ℝ) H)]

private theorem price_algebra {M V k Q U g h W X r T L : ℝ}
    (hk : 0 < k) (hQ : 0 < Q) (hg : 0 < g)
    (hm : 0 ≤ M) (hv : 0 ≤ V) (hx : 0 ≤ X) (ht : 0 ≤ T) (hl : 0 ≤ L)
    (hr : 0 ≤ r) (hH : 0 ≤ h) (hu : 0 ≤ U)
    (hM : M ≤ k/g) (hV : V ≤ 2*U/g)
    (h₁ : X*W^2 ≤ r*h*Q) (h₂ : W^2 ≤ r*h^2) :
    M * (W^2 / (k^2*Q^2) * (T * (2*(V * (L*(2*X*M + 4*V)))))) ≤
      32*T*L*r*((U*h/(Q*g))/g^2 + (U*h/(Q*g))^2/(k*g)) := by
  refine le_trans (b:=k/g * (W^2 / (k^2*Q^2) *
    (T * (2*((2*U/g) * (L*(2*X*(k/g) + 4*(2*U/g)))))))) (by gcongr) ?_
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 8*T*L*U*k)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 32*T*L*U^2)
  have h₅ : 0 ≤ T*L*r*U*h*k*Q := by positivity
  field_simp
  linarith only [h₃,h₄,h₅]

def rowLoss (L : ℕ → ℝ) (q : ℕ) := 32*tauMax q*envelope (spacingLoss L) q

theorem rowLoss_subpower {L : ℕ → ℝ} (hl : Subpower L) : Subpower (rowLoss L) :=
  ((Subpower.const (c:=32) (by norm_num)).mul subpower_tauMax).mul
    (spacingLoss_subpower hl).envelope

variable {q Q x U H K g X : ℕ} [NeZero Q]
  {a : ℤ} {L : ℕ → ℝ} {r : ℝ}

/-- Arithmetic data shared by one exact-gcd contribution. -/
structure GroupData (a : ℤ) (q Q U H K g : ℕ) : Prop where
  group_pos : 0 < g
  group_le : g ≤ K
  full : Q*g = q
  lower : 1 < Q
  unit : IsCoprime a (Q:ℤ)
  targets : K ≤ U
  short : U ≤ q
  side : 0 < H

omit [NeZero Q] in
theorem GroupData.le (d : GroupData a q Q U H K g) : Q ≤ q := by
  rw [← d.full]
  exact Nat.le_mul_of_pos_right _ d.group_pos

omit [NeZero Q] in
theorem GroupData.kpos (d : GroupData a q Q U H K g) : 0 < K :=
  d.group_pos.trans_le d.group_le

omit [NeZero Q] in
theorem GroupData.span (d : GroupData a q Q U H K g) (x : ℕ) : span x U g ≤ Q :=
  span_le_modulus x d.group_pos (d.full.symm ▸ d.short)

theorem price_gain (hl : Subpower L) (h : BoxBound L)
    (d : GroupData a q Q U H K g) (hr : 0 ≤ r) (hgain : Gain Q H X r) (x : ℕ) :
    ((K/g:ℕ):ℝ) * blockPrice a x U H K g Q X ≤
      rowLoss L q * r * (mass q U H / g^2 + mass q U H ^ 2/(K*g)) := by
  have hq := d.lower.le.trans d.le
  have ht := subpower_tauMax.pos hq
  have hs := (spacingLoss_subpower hl).pos d.lower.le
  have hk := d.kpos
  have hg := d.group_pos
  have hQ := d.lower
  have hm := (Nat.div_le_self K g).trans (d.targets.trans d.short)
  refine (mul_le_mul_of_nonneg_left
    (blockPrice_raw hl h d.lower d.le d.unit (d.span x) hm H X)
      (Nat.cast_nonneg (K/g))).trans ?_
  have hv := span_le x hg (d.group_le.trans d.targets)
  have hp := price_algebra (M:=((K/g:ℕ):ℝ)) (k:=(K:ℝ)) (Q:=(Q:ℝ))
    (g:=(g:ℝ)) (V:=(span x U g:ℝ)) (X:=(X:ℝ)) (h:=(H:ℝ)) (U:=(U:ℝ))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) ht.le hs.le hr (by positivity) (by positivity) Nat.cast_div_le hv
    hgain.1 hgain.2
  rw [← Nat.cast_mul Q g, d.full] at hp
  have hl' := le_envelope (spacingLoss L) d.lower.le
    (d.le.trans (Nat.le_self_pow (by decide : 2 ≠ 0) q))
  refine hp.trans ?_
  unfold rowLoss mass
  gcongr

theorem uniform_row_block (hl : Subpower L) (h : BoxBound L)
    (d : GroupData a q Q U H K g) (hx : 0 < X) (x : ℕ) :
    rowBlock a x U H K g Q X ≤
      rowLoss L q * 2 * (mass q U H / g^2 + mass q U H ^ 2/(K*g)) :=
  (rowBlock_le _ _ _ _ _ _ _ hx).trans (price_gain hl h d (by norm_num) (gain_uniform hx Q H) x)

end BeyondBox.HyperTranslate
