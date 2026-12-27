module

public import BeyondBox.MovingDimension.Control
public import BeyondBox.Intervals.Primitive

/-!
# Signed counts and arbitrary endpoint conventions
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Real BeyondBox.Pairs.Spectrum BeyondBox.SelbergArc
open scoped Classical

namespace BeyondBox.MovingDimension

open scoped Topology ENNReal

variable {ι : Type*} {s : ℕ → Finset ι} {ξ : ι → ℝ}
variable {N M i j m : ℕ} {μ t θ ε D d K c C A γ δ p q u v x y a b r : ℝ}

def primitive (f : Finset ι) (ξ : ι → ℝ) (y a : ℝ) :=
  if 0 ≤ a then count f ξ y 0 a else -count f ξ y a (-a)

theorem count_add {w : ℝ} (ha : u ≤ v) (hb : v ≤ w) (hc : w-u ≤ 1)
    (f : Finset ι) (ξ : ι → ℝ) (y : ℝ) :
    count f ξ y u (w-u) = count f ξ y u (v-u) + count f ξ y v (w-v) := by
  simp only [count_eq_hits,hit_add ha hb hc,sum_add_distrib]

theorem count_signed (ha : |a| ≤ 1/4) (hb : |b| ≤ 1/4) (hab : a ≤ b)
    (f : Finset ι) (ξ : ι → ℝ) (y : ℝ) :
    count f ξ y a (b-a) = primitive f ξ y b - primitive f ξ y a := by
  rw [abs_le] at ha hb
  unfold primitive
  by_cases hl : 0 ≤ a
  · rw [ite_eq_left hl,ite_eq_left (hl.trans hab)]
    have h := count_add hl hab (by linarith) f ξ y
    rw [sub_zero,sub_zero] at h
    linarith
  rw [ite_eq_right hl]
  by_cases hu : 0 ≤ b
  · rw [ite_eq_left hu]
    have h := count_add (le_of_not_ge hl) hu (by linarith) f ξ y
    rw [zero_sub,sub_zero] at h
    linarith
  rw [ite_eq_right hu]
  have h := count_add hab (le_of_not_ge hu) (by linarith) f ξ y
  rw [zero_sub,zero_sub] at h
  linarith

theorem AllWidths.endpoint (h : AllWidths s ξ y t) (a : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, 0 < p → p⁻¹ ≤ (N:ℝ)^t → |a*p| ≤ 1/4 →
      |primitive (s N) ξ y (a*p)/((s N).card*p)-a| < ε := by
  by_cases ha : a = 0
  · subst a
    have hz (f : Finset ι) : count f ξ y 0 0 = 0 := by simp [count]
    exact Eventually.of_forall fun N p _ _ _ => by simp [primitive,hz,he]
  have hp := abs_pos.mpr ha
  let neg := decide (a < 0)
  have hg := h |a|⁻¹ (by positivity) neg (ε/|a|) (by positivity)
  filter_upwards [hg] with N hn p hq hs hh
  rw [abs_mul,abs_of_pos hq] at hh
  have hi := hn (|a| * p) (by positivity) hh (by rw [mul_inv,window]; gcongr)
  rw [lt_div_iff₀ hp] at hi
  have hx : primitive (s N) ξ y (a*p)/((s N).card*p)-a =
      (side s ξ y neg N (|a| * p) / ((s N).card*(|a| * p)) - 1)*a := by
    by_cases hM : (s N).card = 0
    · simp [hM]
    have hM' : 0 < ((s N).card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM
    rcases lt_or_gt_of_ne ha with h' | h'
    · simp only [primitive,ite_eq_right (mul_neg_of_neg_of_pos h' hq).not_ge,
        side,left,neg,decide_eq_true h',↓reduceIte,abs_of_neg h',neg_mul,neg_neg]
      field_simp
    simp only [primitive,ite_eq_left (mul_pos h' hq).le,side,left,neg,decide_eq_false h'.not_gt,
      Bool.false_eq_true,↓reduceIte,abs_of_pos h']
    field_simp
  rw [hx,abs_mul]
  exact hi

theorem AllWidths.half_open (h : AllWidths s ξ y t) (hab : a ≤ b) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, 0 < p → p⁻¹ ≤ (N:ℝ)^t → |a*p| ≤ 1/4 → |b*p| ≤ 1/4 →
      |count (s N) ξ y (a*p) ((b-a)*p)/((s N).card*p)-(b-a)| < ε := by
  filter_upwards [h.endpoint a (half_pos he),h.endpoint b (half_pos he)]
    with N ha hb p hp hs hl hu
  have hx := ha p hp hs hl
  have hy := hb p hp hs hu
  rw [sub_mul,count_signed hl hu (mul_le_mul_of_nonneg_right hab hp.le),sub_div]
  rw [abs_lt] at hx hy ⊢
  constructor <;> linarith

theorem inside_outside {J : Set ℝ} (hl : Set.Ioo a b ⊆ J) (hu : J ⊆ Set.Icc a b)
    (hd : 0 < δ) (hp : 0 < p) (f : Finset ι) (ξ : ι → ℝ) (y : ℝ) :
    count f ξ y ((a+δ)*p) ((b-δ-(a+δ))*p) ≤ intervalCount f ξ y p J ∧
    intervalCount f ξ y p J ≤ count f ξ y ((a-δ)*p) ((b+δ-(a-δ))*p) := by
  have h := mul_pos hd hp
  simp only [count,intervalCount,sum_boole]
  constructor
  · apply Nat.cast_le.mpr
    refine card_le_card fun i hi => ?_
    obtain ⟨hi,z,hz⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi,z,(ξ i-y-z)/p,hl ?_,(div_mul_cancel₀ _ hp.ne').symm⟩
    rw [Set.mem_Ioo,lt_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> linarith [hz.1,hz.2]
  apply Nat.cast_le.mpr
  refine card_le_card fun i hi => ?_
  obtain ⟨hi,z,w,hw,hz⟩ := mem_filter.mp hi
  obtain ⟨ha,hb⟩ := hu hw
  refine mem_filter.mpr ⟨hi,z,?_⟩
  rw [hz,Set.mem_Ico]
  constructor <;> linarith [mul_le_mul_of_nonneg_right ha hp.le,mul_le_mul_of_nonneg_right hb hp.le]

theorem cutoff_room (hp : 0 < p) (hq : p ≤ cutoff a b) (hx : |x| ≤ max |a| |b|)
    (hδ : |δ| ≤ 1) : |(x+δ)*p| ≤ 1/4 := by
  have hm : 0 ≤ max |a| |b| := (abs_nonneg _).trans (le_max_left _ _)
  rw [cutoff,le_div_iff₀ (by positivity)] at hq
  rw [abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_right ((abs_add_le x δ).trans (add_le_add hx hδ)) hp.le).trans
    (by linarith)

/-- A single length threshold suffices for all choices of the two endpoints of `J`. -/
theorem AllWidths.intervals (h : AllWidths s ξ y t) (hab : a < b) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, (N:ℝ)^(-t) ≤ p → p ≤ cutoff a b →
      ∀ J : Set ℝ, Set.Ioo a b ⊆ J → J ⊆ Set.Icc a b →
        |intervalCount (s N) ξ y p J / ((s N).card*p) - (b-a)| < ε := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min (by positivity : 0 < ε/4)
    (lt_min (by norm_num : (0:ℝ)<1) (half_pos (sub_pos.mpr hab))))
  obtain ⟨hε,h₁,h₂⟩ := (show δ < ε/4 ∧ δ < 1 ∧ δ < (b-a)/2 by
    simpa only [lt_min_iff] using hδ')
  have ha : a+δ ≤ b-δ := by linarith
  have hb : a-δ ≤ b+δ := by linarith
  filter_upwards [h.half_open ha (half_pos he),h.half_open hb (half_pos he),
    eventually_gt_atTop 0] with N hl hu hn p hr hq J hJ hJ'
  have hp := lt_of_lt_of_le (by positivity : 0 < (N:ℝ)^(-t)) hr
  rw [rpow_neg (by positivity),inv_le_comm₀ (by positivity) hp] at hr
  have hd : |δ| ≤ 1 := by rw [abs_of_pos hδ]; exact h₁.le
  have hd' : |-δ| ≤ 1 := by rwa [abs_neg]
  have hm := hl p hp hr (cutoff_room hp hq (le_max_left ..) hd)
    (by rw [sub_eq_add_neg]; exact cutoff_room hp hq (le_max_right ..) hd')
  have hn' := hu p hp hr
    (by rw [sub_eq_add_neg]; exact cutoff_room hp hq (le_max_left ..) hd')
    (cutoff_room hp hq (le_max_right ..) hd)
  have hh := inside_outside hJ hJ' hδ hp (s N) ξ y
  have h₀ : 0 ≤ ((s N).card:ℝ)*p := by positivity
  rw [abs_lt] at hm hn' ⊢
  constructor <;> linarith [div_le_div_of_nonneg_right hh.1 h₀,div_le_div_of_nonneg_right hh.2 h₀]

theorem AllWidths.regular (h : AllWidths s ξ y t) : Regular s ξ t y := by
  intro a b hab J hl hu ε he
  filter_upwards [h.intervals hab he] with N hn p hp hq
  exact hn p hp hq J hl hu

end BeyondBox.MovingDimension
