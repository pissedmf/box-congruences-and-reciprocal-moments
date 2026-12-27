module

public import BeyondBox.HyperTranslate.Spacing
public import BeyondBox.HyperTranslate.Spectral

/-!
# Dyadic summation of the geometric kernel along a family of inverses
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Size (segmentN)
open Pairs.Targets (progression)
open HyperCompletion

variable {Q x U g T X : ℕ} [NeZero Q] {a : ℤ} {k : ZMod Q} {L : ℕ → ℝ}

def offCentre (a : ℤ) (x U g : ℕ) (k z : ZMod Q) (X : ℕ) :=
  (unitsIn Q x U g).filter fun w => k * inverse a w - z ∈ shell Q X

def atCentre (a : ℤ) (x U g : ℕ) (k z : ZMod Q) :=
  (unitsIn Q x U g).filter fun w => k * inverse a w - z = 0

theorem offCentre_card (hl : Subpower L) (h : BoxBound L) (hq : 1 < Q)
    (ha : IsCoprime a (Q:ℤ)) (hk : IsUnit k)
    (x U g : ℕ) (z : ZMod Q) (X : ℕ) :
    ((offCentre a x U g k z X).card:ℝ) ≤
      4*L Q*(1+(span x U g:ℝ)*(2*X)/Q) := by
  have hs : offCentre a x U g k z X ⊆
      nearInverse x U g a k z (2*X) ∪ nearInverse x U g a (-k) (-z) (2*X) := by
    intro w hw
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hw
    let t := k * inverse a w - z
    obtain ⟨hne,_,hu⟩ := mem_shell.mp h₂
    have hr : radius t ∈ segmentN (2*X) := mem_Icc.mpr ⟨radius_pos hne, hu.le⟩
    rcases signed_radius t with he | he
    · exact mem_union_left _ (mem_filter.mpr ⟨h₁, _, hr, by rw [he]; unfold t; ring⟩)
    · refine mem_union_right _ (mem_filter.mpr ⟨h₁, _, hr, ?_⟩)
      unfold t at he
      linear_combination he
  have hc := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at hc
  refine hc.trans ((add_le_add (nearInverse_le hl h hq ha hk x U g z (2*X))
    (nearInverse_le hl h hq ha hk.neg x U g (-z) (2*X))).trans_eq ?_)
  push_cast
  ring

theorem atCentre_card (hl : Subpower L) (h : BoxBound L) (hq : 1 < Q)
    (ha : IsCoprime a (Q:ℤ)) (hk : IsUnit k)
    {z : ZMod Q} (hz : ∀ w ∈ unitsIn Q x U g, k * inverse a w = z → span x U g ≤ Q) :
    ((atCentre a x U g k z).card:ℝ) ≤ 4*L Q := by
  have hp := hl.pos hq.le
  rcases (atCentre a x U g k z).eq_empty_or_nonempty with he | ⟨w,hw⟩
  · rw [he, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hw',he⟩ := mem_filter.mp hw
  have ht : (span x U g:ℝ)/Q ≤ 1 :=
    (div_le_one (by exact_mod_cast (zero_lt_one.trans hq))).mpr
      (Nat.cast_le.mpr (hz w hw' (sub_eq_zero.mp he)))
  have hs : atCentre a x U g k z ⊆ nearInverse x U g a k (z-1) 1 := by
    intro v hv
    obtain ⟨hv',he'⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv', 1, mem_Icc.mpr ⟨le_rfl, le_rfl⟩,
      by rw [sub_eq_zero.mp he', Nat.cast_one, sub_add_cancel]⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans
    ((nearInverse_le hl h hq ha hk x U g (z-1) 1).trans ?_)
  rw [Nat.cast_one, mul_one]
  linarith only [mul_le_mul_of_nonneg_left ht hp.le]

theorem shell_preimage (S : Finset ℕ) (F : ℕ → ZMod Q) (f : ℕ → ℝ) :
    (∑ w ∈ S, f w) =
      (∑ w ∈ S with F w = 0, f w) +
      ∑ i ∈ levels Q, ∑ w ∈ S with F w ∈ shell Q (2^i), f w := by
  have h (R : Finset (ZMod Q)) :
      (∑ z ∈ R, ∑ w ∈ S with F w = z, f w) = ∑ w ∈ S with F w ∈ R, f w := by
    simp only [sum_filter]
    rw [sum_comm]
    simp
  rw [← sum_fiberwise S F, ← add_sum_erase _ _ (mem_univ 0), sum_shells]
  simp_rw [h]

theorem offCentre_mass (hl : Subpower L) (h : BoxBound L) (hq : 1 < Q)
    (ha : IsCoprime a (Q:ℤ)) (hk : IsUnit k)
    (x U g : ℕ) (z : ZMod Q) (hX : 0 < X) (T : ℕ) :
    (∑ w ∈ offCentre a x U g k z X, ‖progression (k * inverse a w - z) T‖) ≤
      4*L Q*(T + 4*(span x U g:ℝ)) := by
  have hp := hl.pos hq.le
  have hw := window_nonneg Q T X
  refine (common_bound (fun w hw => progression_window
    (mem_filter.mp hw).2 hX T)).trans ?_
  refine (mul_le_mul_of_nonneg_right (offCentre_card hl h hq ha hk x U g z X) hw).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₁ : window Q T X ≤ T := (window_le _ _ _).trans (Nat.cast_le.mpr (min_le_left _ _))
  have h₂ := mul_le_mul_of_nonneg_left (weight_window hX Q T)
    (Nat.cast_nonneg (α:=ℝ) (span x U g))
  have h₃ : 0 < (Q:ℝ) := by exact_mod_cast (zero_lt_one.trans hq)
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  refine add_le_add h₁ ?_
  rw [div_le_iff₀ h₃]
  linarith

def spacingLoss (L : ℕ → ℝ) (Q : ℕ) := (1+budget Q)* (4*L Q)

theorem spacingLoss_subpower (hl : Subpower L) : Subpower (spacingLoss L) :=
  ((Subpower.const (c:=1) le_rfl).add subpower_budget).mul
    ((Subpower.const (c:=4) (by norm_num)).mul hl)

theorem spacing_mass (hl : Subpower L) (h : BoxBound L) (hq : 1 < Q)
    (ha : IsCoprime a (Q:ℤ)) (hk : IsUnit k)
    {z : ZMod Q} (hz : ∀ w ∈ unitsIn Q x U g, k * inverse a w = z → span x U g ≤ Q)
    (T : ℕ) :
    (∑ w ∈ unitsIn Q x U g, ‖progression (k * inverse a w - z) T‖) ≤
      spacingLoss L Q * (T + 4*(span x U g:ℝ)) := by
  have hp := hl.pos hq.le
  rw [shell_preimage _ (fun w => k * inverse a w - z), spacingLoss, add_mul, one_mul,
    add_mul, mul_assoc (budget Q)]
  refine add_le_add ?_ (common_bound fun _ _ =>
    offCentre_mass hl h hq ha hk x U g z (by positivity) T)
  refine (common_bound fun w _ => progression_trivial (k * inverse a w - z) T).trans ?_
  exact mul_le_mul (atCentre_card hl h hq ha hk hz)
    (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)

end BeyondBox.HyperTranslate
