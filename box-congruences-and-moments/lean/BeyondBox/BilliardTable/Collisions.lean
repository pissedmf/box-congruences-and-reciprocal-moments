module

public import BeyondBox.BilliardTable.Resample

/-!
# Avoiding repetitions and finding the highest bin of disagreement
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

theorem flag_union {α : Type} (s : Finset α) (P : Prop) (f : α → Prop)
    (h : P → ∃ a ∈ s, f a) :
    flag P ≤ ∑ i ∈ s, flag (f i) := by
  by_cases hh : P
  · obtain ⟨a,ha,hfa⟩ := h hh
    have hi := single_le_sum (f := fun i => flag (f i)) (fun i _ => flag_nonneg _) ha
    simpa [flag, hfa, hh] using hi
  simp [flag, hh]

theorem fine_prob (mt : Mertens) {T : ℝ} (hT : Wide T) {m : ℕ} {n : Counts m}
    (hn : Above n) {F : Finset ℕ} (hF : Sparse (bins mt hT.large m) F) :
    let D := bins mt hT.large m
    (D.model n).law.avg (fun w => flag (¬Fine D n F w)) ≤ 1 / 8 := by
  let D := bins mt hT.large m
  let f (w : D.Sample n) (t : Buckets.Slot n) :=
    (w t.1 t.2).val ∈ blocked D n F w t.1 t.2
  have he (w : D.Sample n) : flag (¬Fine D n F w) ≤
      ∑ t : Buckets.Slot n, flag (f w t) := by
    refine flag_union _ _ _ fun h => ?_
    by_contra! hh
    exact h (fine_of_clear D n F w (fun j k => hh ⟨j,k⟩ (mem_univ _)))
  refine ((D.model n).law.mono he).trans ?_
  rw [Law.sum _ _ (fun w t => flag (f w t)), Fintype.sum_sigma]
  refine le_trans ?_ (loss_sum hT m)
  refine sum_le_sum fun j _ => ?_
  refine (sum_le_card_nsmul _ _ _ (fun k _ => single_block mt hT hn hF j k)).trans ?_
  rw [nsmul_eq_mul, card_univ, Fintype.card_fin, loss, ← mul_div_assoc]
  have h : (n j : ℝ) ≤ j.val + 1 := by exact_mod_cast hn.few j
  exact div_le_div_of_nonneg_right
    (by nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (j.val:ℝ)+1)])
    (sq_nonneg _)

theorem draw_short (mt : Mertens) {T : ℝ} (hT : Wide T) {m : ℕ}
    (j : Fin m) (x : ℝ) :
    let D := bins mt hT.large m
    (D.draw j).avg (fun p => flag (|log p.val - x| ≤ 2)) ≤
      14 / binScale T (j.val+1) := by
  let D := bins mt hT.large m
  have hp : 0 < binScale T (j.val+1) := by linarith [binScale_big hT.large (j.val+1)]
  change (D.draw j).avg (fun p => flag (|log p.val - x| ≤ 2)) ≤ _
  rw [draw_filter D j (fun p => |log p - x| ≤ 2), div_le_iff₀ (D.pos j)]
  refine (bin_interval mt hT.large j x).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bin_half mt hT.large j) (by positivity))
  exact le_of_eq (by ring)

end BeyondBox.BilliardTable

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

variable {m : ℕ} (D : Buckets (Fin m)) (n : Counts m)

def point (w : D.Sample n) (s : Finset (Buckets.Slot n)) :=
  ∑ i ∈ s, log (D.picked n w i)

def close (w : D.Sample n) (s t : Finset (Buckets.Slot n)) :=
  flag (|point D n w s - point D n w t| ≤ 2)

theorem point_unchanged (w : D.Sample n) (s : Finset (Buckets.Slot n))
    (j : Fin m) (k : Fin (n j)) (u : D.primes j) (h : (⟨j,k⟩ : Buckets.Slot n) ∉ s) :
    point D n (redraw D n w j k u) s = point D n w s := by
  refine sum_congr rfl fun t ht => ?_
  rw [redraw_other D n w j k u t (by intro e; exact h (e ▸ ht))]

theorem point_changed (w : D.Sample n) (s : Finset (Buckets.Slot n))
    (j : Fin m) (k : Fin (n j)) (u : D.primes j) (h : (⟨j,k⟩ : Buckets.Slot n) ∈ s) :
    point D n (redraw D n w j k u) s =
      log u.val + point D n w (s.erase ⟨j,k⟩) := by
  conv_lhs =>
    unfold point
    rw [← add_sum_erase _ _ h]
  erw [redraw_self D n w j k u]
  exact congrArg (log u.val + ·) (point_unchanged D n w _ j k u (notMem_erase _ _))

variable {D n} {T : ℝ}

theorem close_one (mt : Mertens) (hT : Wide T) (s t : Finset (Buckets.Slot n))
    (j : Fin m) (k : Fin (n j)) (hs : (⟨j,k⟩ : Buckets.Slot n) ∈ s)
    (ht : (⟨j,k⟩ : Buckets.Slot n) ∉ t) :
    let D := bins mt hT.large m
    (D.model n).law.avg (fun w => close D n w s t) ≤ 14 / binScale T (j.val+1) := by
  let D := bins mt hT.large m
  refine single_draw D n _ j k (fun w => ?_)
  let x := point D n w t - point D n w (s.erase ⟨j,k⟩)
  refine le_trans ?_ (draw_short mt hT j x)
  refine Law.mono _ fun u => ?_
  erw [close, point_changed D n w s j k u hs, point_unchanged D n w t j k u ht,
    show log u.val + point D n w (s.erase ⟨j,k⟩) - point D n w t = log u.val - x by
      unfold x; ring]

def agrees (s t : Finset (Buckets.Slot n)) (j : Fin m) : Prop :=
  ∀ i : Buckets.Slot n, j.val < i.1.val → (i ∈ s ↔ i ∈ t)

theorem close_avg (mt : Mertens) (hT : Wide T) (s t : Finset (Buckets.Slot n)) :
    let D := bins mt hT.large m
    (D.model n).law.avg (fun w => close D n w s t) ≤
    flag (s = t) + ∑ j : Fin m, 14 / binScale T (j.val+1) * flag (agrees s t j) := by
  let D := bins mt hT.large m
  have hnn (j : Fin m) (_ : j ∈ univ) :
      0 ≤ 14 / binScale T (j.val+1) * flag (agrees s t j) :=
    mul_nonneg (div_nonneg (by norm_num) (binScale_pos (by linarith [hT.large]) _).le)
      (flag_nonneg _)
  by_cases he : s = t
  · refine le_add_of_le_of_nonneg ?_ (sum_nonneg hnn)
    apply Law.bound
    intro w
    simp [close, he, flag]
  let V := univ.filter fun i : Buckets.Slot n => ¬(i ∈ s ↔ i ∈ t)
  have hv : V.Nonempty := by
    by_contra! hn
    apply he
    ext i
    by_contra hi
    have h : i ∈ V := mem_filter.mpr ⟨mem_univ _,hi⟩
    simp [hn] at h
  obtain ⟨⟨j,k⟩, hj, hmax⟩ := exists_max_image V (fun i => i.1.val) hv
  have hag : agrees s t j := by
    intro i hi
    by_contra hh
    exact hi.not_ge (hmax i (mem_filter.mpr ⟨mem_univ _,hh⟩))
  refine le_add_of_nonneg_of_le (flag_nonneg _) (le_trans ?_ (single_le_sum hnn (mem_univ j)))
  rw [show flag (agrees s t j) = 1 by simp [flag,hag], mul_one]
  have hi := (mem_filter.mp hj).2
  by_cases hs : (⟨j,k⟩ : Buckets.Slot n) ∈ s
  · exact close_one mt hT s t j k hs (fun ht => hi (iff_of_true hs ht))
  have ht : (⟨j,k⟩ : Buckets.Slot n) ∈ t := by tauto
  have eq : (fun w : D.Sample n => close D n w s t) = fun w => close D n w t s := by
    funext w
    rw [close,close,abs_sub_comm]
  rw [eq]
  exact close_one mt hT t s j k ht hs

end BeyondBox.BilliardTable
