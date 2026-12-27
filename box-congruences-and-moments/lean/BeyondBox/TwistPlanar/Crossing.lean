module

public import BeyondBox.TwistPlanar.Cuts
public import BeyondBox.TwistPlanar.Grid
public import BeyondBox.TwistDirections.Spacing

/-!
# Uniform discrepancy under translations inside a single tile
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.TwistFrames BeyondBox.TwistDirections
open scoped Classical

namespace BeyondBox.TwistPlanar

private theorem changed (L : Finset Vec) (P Q : Vec → Prop) :
    |((L.filter P).card : ℝ) - (L.filter Q).card| ≤
      ((L.filter fun v => ¬ (P v ↔ Q v)).card : ℝ) := by
  simp only [card_eq_sum_ones, Nat.cast_sum, sum_filter, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro v _
  by_cases h : P v <;> by_cases k : Q v <;> simp [h, k]

private theorem one_line (S : Finset Vec) (a : Vec → ℤ) {P : ℝ → Prop} (hp : Cuts P 10)
    {t Δ : ℝ} (ht : 0 ≤ t) (ht' : t < Δ)
    (hs : ∀ v ∈ S, ¬ (P (a v) ↔ P ((a v : ℝ) + t)))
    (hg : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → Δ ≤ |(a v : ℝ) - a w|) : S.card ≤ 10 := by
  obtain ⟨C,hC,h⟩ := hp
  have f (v : S) : ∃ c ∈ C, (a v : ℝ) ≤ c ∧ c ≤ (a v : ℝ) + t :=
    h _ _ (le_add_of_nonneg_right ht) (hs _ v.2)
  let F (v : S) : C := ⟨(f v).choose, (f v).choose_spec.1⟩
  have hh (v : S) : (a v : ℝ) ≤ (F v).val ∧ (F v).val ≤ (a v : ℝ) + t :=
    (f v).choose_spec.2
  refine le_trans (card_le_card_of_injective (f := F) ?_) hC
  intro v w he
  by_contra hne
  have hk := hg _ v.2 _ w.2 (fun eq => hne (Subtype.ext eq))
  have hx := hh v
  rw [he] at hx
  obtain ⟨h₁,h₂⟩ := hh w
  exact hk.not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)

private theorem shift_count (L : Finset Vec) (k a : Vec → ℤ) (P : ℤ → ℝ → Prop)
    {Y t Δ : ℝ} (b : ℝ) (hY : 0 ≤ Y) (ht : 0 ≤ t) (ht' : t < Δ)
    (hc : ∀ i, Cuts (P i) 10) (hb : ∀ i x, P i x → |(i:ℝ)+b| ≤ Y)
    (hg : ∀ v ∈ L, ∀ w ∈ L, k v = k w → v ≠ w → Δ ≤ |(a v : ℝ) - a w|) :
    |((L.filter fun v => P (k v) (a v)).card : ℝ) -
      (L.filter fun v => P (k v) ((a v : ℝ) + t)).card| ≤ 10 * (1 + 2 * Y) := by
  let S := L.filter fun v => ¬ (P (k v) (a v) ↔ P (k v) ((a v : ℝ) + t))
  have hs (v) (hv : v ∈ S) := (mem_filter.mp hv).2
  have hl (v) (hv : v ∈ S) := (mem_filter.mp hv).1
  have hrow (i) : (S.filter fun v => k v = i).card ≤ 10 := by
    apply one_line _ a (hc i) ht ht'
    · intro v hv
      obtain ⟨hv,hi⟩ := mem_filter.mp hv
      rw [← hi]
      exact hs v hv
    intro v hv w hw hne
    obtain ⟨hv,hi⟩ := mem_filter.mp hv
    obtain ⟨hw,hj⟩ := mem_filter.mp hw
    exact hg v (hl _ hv) w (hl _ hw) (hi.trans hj.symm) hne
  have hsize : S.card ≤ 10 * (S.image k).card := by
    rw [card_eq_sum_card_image k S]
    refine (sum_le_sum fun i _ => hrow i).trans_eq ?_
    rw [sum_const, smul_eq_mul, mul_comm]
  have he (i) (hi : i ∈ S.image k) : (i:ℝ) + b ∈ Set.Icc (-Y) Y := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    apply abs_le.mp
    by_contra h
    exact hs v hv (iff_of_false (fun hx => h (hb _ _ hx)) (fun hx => h (hb _ _ hx)))
  have hsep (i : ℤ) (_ : i ∈ S.image k) (j : ℤ) (_ : j ∈ S.image k) (hne : i ≠ j) :
      (1:ℝ) ≤ |((i:ℝ)+b) - (j+b)| := by
    rw [add_sub_add_right_eq_sub]
    exact_mod_cast step_gap (n := 1) (by simp) hne
  have hcard := separated_in_interval (S.image k) (fun i => (i:ℝ)+b)
    (neg_le_self hY) zero_lt_one he hsep
  rw [div_one, sub_neg_eq_add, ← two_mul] at hcard
  apply le_trans (changed L _ _)
  exact (show (S.card:ℝ) ≤ 10 * ((S.image k).card:ℝ) by exact_mod_cast hsize).trans
    (mul_le_mul_of_nonneg_left hcard (by norm_num))

def count (L : Finset Vec) (W : Set Plane) (t : Plane) : ℝ :=
  ((L.filter fun v => emb v + t ∈ W).card : ℝ)

/-- Crossing first horizontally and then vertically costs at most ten
points per row or column, even for a slice on a boundary component. -/
theorem count_shift (A B : ℤ) {η U : ℝ} (hη : 0 < η) (hU : 0 < U)
    {d g r : ℕ} {t : Plane} (ht : t ∈ tile d g) :
    |count (pool d g r (U/η)) (win A B η U) 0 -
     count (pool d g r (U/η)) (win A B η U) t| ≤ 20 * (1 + 2 * (U/η)) := by
  let L := pool d g r (U/η)
  let W := win A B η U
  have hY := div_nonneg hU.le hη.le
  have hor := shift_count L Prod.snd Prod.fst (fun i x => (x,(i:ℝ)) ∈ W)
    0 hY ht.1.1 ht.1.2 (fun i => horizontal_cuts A B η U i)
    (fun _ _ h => by simpa only [add_zero] using h.2.2)
    (fun _ hv _ hw he hne => step_gap (lat_horizontal (pool_lat hv) (pool_lat hw) he)
      (fun hf => hne (Prod.ext hf he)))
  have ver := shift_count L Prod.fst Prod.snd (fun i y => ((i:ℝ) + t.1,y) ∈ W)
    t.1 hY ht.2.1 ht.2.2 (fun i => vertical_cuts A B η U _)
    (fun _ _ h => h.2.1)
    (fun _ hv _ hw he hne => step_gap (dvd_sub (pool_lat hv).1 (pool_lat hw).1)
      (fun hf => hne (Prod.ext he hf)))
  unfold count
  simp only [add_zero]
  exact (abs_sub_le _ _ _).trans ((add_le_add hor ver).trans_eq (by ring))

end BeyondBox.TwistPlanar
