module

public import BeyondBox.BilliardTable.Collisions
public import BeyondBox.BilliardTable.Coprime
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The collision moment and a separated family of divisors
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

variable {m : ℕ} {n : Counts m} {T C : ℝ}

theorem agrees_count (s : Finset (Buckets.Slot n)) (j : Fin m) :
    ∑ t : Finset (Buckets.Slot n), flag (agrees s t j) ≤ (2:ℝ)^used n (j.val+1) := by
  let W := (univ.filter (fun i : Fin m => i.val < j.val+1)).sigma
    fun i => (univ : Finset (Fin (n i)))
  have hw : W.card = used n (j.val+1) := by simp [W, card_sigma, used]
  let H := univ.filter (fun t : Finset (Buckets.Slot n) => agrees s t j)
  have hcard : H.card ≤ W.powerset.card := by
    apply card_le_card_of_injOn (fun t => t ∩ W)
    · exact fun _ _ => mem_powerset.mpr inter_subset_right
    intro t ht u hu he
    ext i
    by_cases hi : j.val < i.1.val
    · exact ((mem_filter.mp ht).2 _ hi).symm.trans ((mem_filter.mp hu).2 _ hi)
    have hi' : i ∈ W :=
      mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩, mem_univ _⟩
    change t ∩ W = u ∩ W at he
    simpa only [mem_inter, hi', and_true] using
      (show i ∈ t ∩ W ↔ i ∈ u ∩ W by rw [he])
  rw [card_powerset, hw] at hcard
  unfold flag
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hcard

theorem cost_bin (hn : Above n) (hT : Wide T) (j : Fin m) :
    (14 / binScale T (j.val+1)) * (2:ℝ)^used n (j.val+1) ≤ visit n (j.val+1) := by
  have ht := hT.large
  have hp : 0 < T := by linarith
  have hs : j.val + 1 = used n (j.val+1) + height n (j.val+1) :=
    (Nat.add_sub_of_le (hn (j.val+1) j.isLt)).symm
  unfold binScale visit
  conv_lhs =>
    lhs
    rhs
    rhs
    rw [hs, pow_add]
  field_simp
  linarith

theorem single_avg (mt : Mertens) (hT : Wide T) (hn : Excursion C n)
    (s : Finset (Buckets.Slot n)) :
    let D := bins mt hT.large m
    (D.model n).law.avg (fun w => ∑ t : Finset (Buckets.Slot n), close D n w s t) ≤ 1 + C := by
  let D := bins mt hT.large m
  change (D.model n).law.avg _ ≤ _
  rw [Law.sum _ _ (fun w t => close D n w s t)]
  refine (sum_le_sum (fun t _ => close_avg mt hT s t)).trans ?_
  rw [sum_add_distrib, sum_comm (s := (univ : Finset (Finset (Buckets.Slot n))))
    (t := (univ : Finset (Fin m)))]
  refine add_le_add ?_ ?_
  · rw [sum_eq_single s]
    · simp [flag]
    · exact fun t _ ht => by simp [flag, Ne.symm ht]
    · simp
  have hs : ∑ j : Fin m, visit n (j.val+1) ≤ C := by
    rw [Fin.sum_univ_eq_sum_range (fun i => visit n (i+1))]
    have he := hn.2.2
    rw [sum_range_succ'] at he
    linarith [visit_pos n 0]
  refine le_trans ?_ hs
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (agrees_count s j)
    (div_nonneg (by norm_num) (binScale_pos (by linarith [hT.large]) _).le)).trans
      (cost_bin hn.1.1 hT j)

def energy (D : Buckets (Fin m)) (n : Counts m) (w : D.Sample n) :=
  ∑ s : Finset (Buckets.Slot n), ∑ t : Finset (Buckets.Slot n), close D n w s t

theorem slot_size (hn : used n m = m) :
    Fintype.card (Finset (Buckets.Slot n)) = 2 ^ m := by
  simp only [Fintype.card_finset, Buckets.Slot, Fintype.card_sigma, Fintype.card_fin]
  rw [← used_all, hn]

theorem energy_bound (mt : Mertens) (hT : Wide T) (hn : Excursion C n) :
    let D := bins mt hT.large m
    (D.model n).law.avg (energy D n) ≤ (2:ℝ)^m * (1+C) := by
  let D := bins mt hT.large m
  change (D.model n).law.avg _ ≤ _
  unfold energy
  rw [Law.sum _ _ (fun w s => ∑ t : Finset (Buckets.Slot n), close D n w s t)]
  refine (sum_le_card_nsmul _ _ _ (fun s _ => single_avg mt hT hn s)).trans_eq ?_
  rw [nsmul_eq_mul, card_univ, slot_size hn.2.1, Nat.cast_pow, Nat.cast_ofNat]

end BeyondBox.BilliardTable

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

theorem pack {α : Type} [Fintype α] (f : α → ℝ) :
    ∃ D : Finset α, (∀ d ∈ D, ∀ e ∈ D, d ≠ e → 1 ≤ |f d - f e|) ∧
      (Fintype.card α : ℝ)^2 ≤ D.card * ∑ s, ∑ t, flag (|f s - f t| ≤ 2) := by
  let ok (D : Finset α) := ∀ d ∈ D, ∀ e ∈ D, d ≠ e → 1 ≤ |f d - f e|
  let S := univ.filter ok
  have hs : S.Nonempty := ⟨∅, by simp [S,ok]⟩
  obtain ⟨D,hD,hmax⟩ := exists_max_image S Finset.card hs
  have hd := (mem_filter.mp hD).2
  have cover (x : α) : ∃ y ∈ D, |f x - f y| ≤ 1 := by
    by_contra! hn
    have hx : x ∉ D := fun h => by have he := hn x h; norm_num at he
    have hi : insert x D ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro d h₁ e h₂ hne
      rcases mem_insert.mp h₁ with rfl|h
      · rcases mem_insert.mp h₂ with rfl|h'
        · exact False.elim (hne rfl)
        exact (hn e h').le
      rcases mem_insert.mp h₂ with rfl|h'
      · rw [abs_sub_comm]
        exact (hn d h).le
      exact hd d h e h' hne
    have he := hmax _ hi
    rw [card_insert_of_notMem hx] at he
    omega
  choose g hg hclose using cover
  let N (y : α) := ((univ.filter fun t => g t = y).card : ℝ)
  have hm : ∀ x ∈ (univ : Finset α), g x ∈ D := fun x _ => hg x
  have hc : (Fintype.card α : ℝ) = ∑ y ∈ D, N y := by
    have h := card_eq_sum_card_fiberwise hm
    rw [card_univ] at h
    unfold N
    exact_mod_cast h
  refine ⟨D, hd, ?_⟩
  rw [hc]
  refine (sq_sum_le_card_mul_sum_sq (s := D) (f := N)).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun y hy => ?_
  have he : N y ^ 2 = ∑ _x ∈ univ.filter (fun x => g x = y), N y := by
    rw [sum_const,nsmul_eq_mul,sq]
  rw [he]
  refine sum_le_sum fun x hx => ?_
  have hx' := (mem_filter.mp hx).2
  rw [show N y = ∑ t, flag (g t = y) by
    unfold N flag; rw [← sum_filter]; simp]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : g t = y
  · have ha := abs_le.mp (hclose x)
    have hb := abs_le.mp (hclose t)
    rw [hx'] at ha
    rw [ht] at hb
    have hh : |f x - f t| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    simp [flag,ht,hh]
  rw [show flag (g t = y) = 0 by simp [flag,ht]]
  exact flag_nonneg _

def Plenty (L : ℝ) (a : ℕ) := ∃ D, Selection a D ∧ L ≤ (D.card : ℝ)

def target (C : ℝ) (m : ℕ) := (2:ℝ)^m / (4 * (1+C))

open Divisor

theorem plenty_of_energy {m : ℕ} {C : ℝ} (hC : 1 ≤ C) (D : Buckets (Fin m))
    (n : Counts m) (hn : used n m = m) (w : D.Sample n)
    (hi : Function.Injective (D.picked n w)) (he : energy D n w ≤ 4 * (2:ℝ)^m * (1+C)) :
    Plenty (target C m) (D.output n w) := by
  obtain ⟨s,hs,hl⟩ := pack (point D n w)
  have h : ListOf (D.picked n w) := ⟨D.prime_at n w, hi⟩
  refine ⟨s.image (item (D.picked n w)), ⟨?_,?_⟩, ?_⟩
  · intro d hd
    obtain ⟨t, _, rfl⟩ := mem_image.mp hd
    exact prod_dvd_prod_of_subset _ _ _ (subset_univ t)
  · intro d hd e he hne
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    rw [h.log_sum,h.log_sum]
    exact hs t ht u hu (by intro h; exact hne (by rw [h]))
  rw [card_image_of_injective _ h.unique]
  change (Fintype.card (Finset (Buckets.Slot n)) : ℝ)^2 ≤ s.card * energy D n w at hl
  rw [slot_size hn, Nat.cast_pow, Nat.cast_ofNat] at hl
  have hr := hl.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  rw [target, div_le_iff₀ (by linarith)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^m)
  linarith

end BeyondBox.BilliardTable
