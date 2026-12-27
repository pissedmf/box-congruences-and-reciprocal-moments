module

public import BeyondBox.HyperCompletion.Progression
public import BeyondBox.HyperCompletion.Loss

/-!
# Dyadic shells of nonzero frequencies
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Size (segmentN segment_card)
open Pairs.Targets (progression geometric weight)
open HyperCompletion

variable {Q X : ℕ} [NeZero Q]

/-- Absolute value of a shortest representative. The shell indexes the residue
itself, so the possible midpoint of an even modulus occurs just once. -/
def radius (t : ZMod Q) : ℕ := min t.val (Q-t.val)

def shell (Q : ℕ) [NeZero Q] (X : ℕ) : Finset (ZMod Q) :=
  (univ.erase 0).filter fun t => X ≤ radius t ∧ radius t < 2*X

def levels (Q : ℕ) := range (Nat.log 2 Q+1)

def budget (Q : ℕ) := ((levels Q).card : ℝ)

theorem radius_pos {t : ZMod Q} (ht : t ≠ 0) : 0 < radius t := by
  have hv : t.val ≠ 0 := by simpa using ht
  exact lt_min (Nat.pos_of_ne_zero hv) (Nat.sub_pos_of_lt (ZMod.val_lt _))

theorem radius_le (t : ZMod Q) : radius t ≤ Q :=
  (min_le_left _ _).trans (ZMod.val_lt t).le

theorem signed_radius (t : ZMod Q) :
    (radius t : ZMod Q) = t ∨ - (radius t : ZMod Q) = t := by
  unfold radius
  rcases min_choice t.val (Q-t.val) with he|he
  · left
    rw [he, ZMod.natCast_zmod_val]
  · right
    rw [he, Nat.cast_sub (ZMod.val_lt t).le, ZMod.natCast_self, ZMod.natCast_zmod_val]
    simp

theorem mem_shell {t : ZMod Q} :
    t ∈ shell Q X ↔ t ≠ 0 ∧ X ≤ radius t ∧ radius t < 2*X := by
  simp [shell]

theorem signed_cardinal (t : ZMod Q) : radius t ≤ Q-1 := by
  exact (min_le_left _ _).trans (Nat.le_pred_of_lt (ZMod.val_lt _))

theorem sum_shell_le (f : ZMod Q → ℝ) (hf : ∀ z, 0 ≤ f z) (X : ℕ) :
    (∑ t ∈ shell Q X, f t) ≤ ∑ j ∈ segmentN (min (Q-1) (2*X)), (f j + f (- (j:ZMod Q))) := by
  let S := segmentN (min (Q-1) (2*X))
  let P := S.image fun j : ℕ => (j:ZMod Q)
  let N := S.image fun j : ℕ => -(j:ZMod Q)
  have hi : Set.InjOn (fun j : ℕ => (j:ZMod Q)) ↑S := by
    intro i hi j hj he
    have ilt := (mem_Icc.mp hi).2.trans (min_le_left _ _)
    have jlt := (mem_Icc.mp hj).2.trans (min_le_left _ _)
    have := NeZero.pos Q
    simpa only [ZMod.val_natCast_of_lt (show i < Q by omega),
      ZMod.val_natCast_of_lt (show j < Q by omega)] using congrArg ZMod.val he
  have hn : Set.InjOn (fun j : ℕ => -(j:ZMod Q)) ↑S :=
    fun _ hj _ hk h => hi hj hk (neg_injective h)
  have hs : shell Q X ⊆ P ∪ N := by
    intro t ht
    obtain ⟨hne, _, hu⟩ := mem_shell.mp ht
    have hj : radius t ∈ S := mem_Icc.mpr ⟨radius_pos hne, le_min (signed_cardinal _) hu.le⟩
    rcases signed_radius t with h|h
    · exact mem_union_left _ (mem_image.mpr ⟨_, hj, h⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_, hj, h⟩)
  rw [sum_add_distrib, ← sum_image hi, ← sum_image hn, ← sum_union_inter]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hf i)).trans
    (le_add_of_nonneg_right (sum_nonneg fun i _ => hf i))

theorem shell_card (X : ℕ) : (shell Q X).card ≤ 4*X := by
  have h := sum_shell_le (Q:=Q) (fun _ => 1) (by intros; norm_num) X
  simp only [sum_const, nsmul_eq_mul, mul_one, segment_card] at h
  have hm : (shell Q X).card ≤ min (Q-1) (2*X) * (1+1) := by exact_mod_cast h
  omega

theorem sum_shells {M : Type*} [AddCommMonoid M] (f : ZMod Q → M) :
    (∑ t ∈ univ.erase 0, f t) = ∑ i ∈ levels Q, ∑ t ∈ shell Q (2^i), f t := by
  have hg : ∀ t ∈ (univ : Finset (ZMod Q)).erase 0, Nat.log 2 (radius t) ∈ levels Q :=
    fun t _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (radius_le _)))
  rw [← sum_fiberwise_of_maps_to hg]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  ext t
  simp only [mem_filter, mem_shell, mem_erase, mem_univ, and_true]
  refine and_congr_right fun ht => ?_
  rw [← pow_succ']
  constructor
  · rintro rfl
    exact ⟨Nat.pow_log_le_self _ (radius_pos ht).ne', Nat.lt_pow_succ_log_self (by decide) _⟩
  · exact fun h => Nat.log_eq_of_pow_le_of_lt_pow h.1 h.2

theorem level_le {i : ℕ} (hi : i ∈ levels Q) : 2^i ≤ Q := by
  exact (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hi))).trans
    (Nat.pow_log_le_self _ (NeZero.ne Q))

theorem subpower_budget : Subpower budget := by
  have hc : 0 < log 2 := log_pos (by norm_num)
  constructor
  · intro q _
    simp [budget, levels]
  intro ε hε
  refine ⟨1/(ε*log 2) + 1, by positivity, ?_⟩
  intro q hq
  have hn : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hl : (Nat.log 2 q:ℝ)*log 2 ≤ log q := by
    have hh : (2:ℝ)^(Nat.log 2 q) ≤ q :=
      by exact_mod_cast Nat.pow_log_le_self 2 (show q ≠ 0 by omega)
    simpa only [log_pow] using log_le_log (by positivity) hh
  have hm := hl.trans (log_le_rpow_div (Nat.cast_nonneg q) hε)
  simp only [budget, levels, card_range, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  refine add_le_add ?_ (one_le_rpow hn hε.le)
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hε] at hm
  linarith

/-- Geometric bound, with a factor two from the two endpoints. -/
theorem progression_shell {t : ZMod Q} (ht : t ∈ shell Q X) (H : ℕ) :
    (X:ℝ) * ‖progression t H‖ ≤ 2*Q := by
  obtain ⟨hne, hlo, _⟩ := mem_shell.mp ht
  have h1 := (radius_pos hne).trans_le (min_le_left _ _)
  have h2 := (radius_pos hne).trans_le (min_le_right _ _)
  have hw := geometric (mem_Ico.mpr ⟨h1, ZMod.val_lt t⟩) H
  rw [ZMod.natCast_zmod_val, weight] at hw
  have hr : (X:ℝ) ≤ t.val := Nat.cast_le.mpr (hlo.trans (min_le_left _ _))
  have hs : (X:ℝ) ≤ (Q-t.val:ℕ) := Nat.cast_le.mpr (hlo.trans (min_le_right _ _))
  calc
    _ ≤ (X:ℝ) * ((Q:ℝ) / t.val + (Q:ℝ)/(Q-t.val:ℕ)) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ ≤ (t.val:ℝ) * ((Q:ℝ)/t.val) + ((Q-t.val:ℕ):ℝ) * ((Q:ℝ)/(Q-t.val:ℕ)) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hr (by positivity))
        (mul_le_mul_of_nonneg_right hs (by positivity))
    _ = _ := by
      rw [mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)]
      ring

theorem progression_shell_sq {t : ZMod Q} (ht : t ∈ shell Q X) (H : ℕ) :
    (X:ℝ) * ‖progression t H‖^2 ≤ 2*Q*(min H Q:ℕ) := by
  rw [sq, ← mul_assoc]
  exact mul_le_mul (progression_shell ht H) (progression_le (mem_shell.mp ht).1 H)
    (norm_nonneg _) (by positivity)

end BeyondBox.HyperTranslate
