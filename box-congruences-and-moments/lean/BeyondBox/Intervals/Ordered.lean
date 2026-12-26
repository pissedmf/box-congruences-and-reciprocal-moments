module

public import BeyondBox.Intervals.Limit

/-!
# Positive and negative differences for an arbitrary real interval
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Spectrum

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

variable {J : Set ℝ}

def intervalHit (x p : ℝ) (J : Set ℝ) (w : ℕ) :=
  ∃ z : ℤ, ∃ y ∈ J, x*w-z = y*p

def reflect (J : Set ℝ) := {y : ℝ | -y ∈ J}

theorem test_range (hl : Set.Ioo a b ⊆ J) (hu : J ⊆ Set.Icc a b) (x : ℝ) (hp : 0 ≤ p) :
    Limit.ArcTest x (a*p) ((b-a)*p) (intervalHit x p J) := by
  constructor
  · rintro w ⟨z,hz⟩
    have h := hz.1.trans hz.2
    have he : 0 < p := hp.lt_of_ne fun he => by simp [← he] at h
    refine ⟨z,(x*w-z)/p,hl ?_,(div_mul_cancel₀ _ he.ne').symm⟩
    rw [Set.mem_Ioo,lt_div_iff₀ he,div_lt_iff₀ he]
    exact ⟨hz.1,by linarith [hz.2]⟩
  rintro w ⟨z,y,hy,hz⟩
  obtain ⟨ha,hb⟩ := hu hy
  refine ⟨z,?_⟩
  rw [hz,sub_mul,add_sub_cancel,Set.mem_Icc]
  exact ⟨mul_le_mul_of_nonneg_right ha hp,mul_le_mul_of_nonneg_right hb hp⟩

def orderedCount (x t : ℝ) (J : Set ℝ) (N : ℕ) :=
  (counted N (intervalHit x (dilation t N) J) +
    counted N (intervalHit x (dilation t N) (reflect J))) / (N:ℝ)^(2-t)

def Ordered (x t : ℝ) := ∀ a b : ℝ, a < b → ∀ J : Set ℝ, Set.Ioo a b ⊆ J →
    J ⊆ Set.Icc a b → Tendsto (orderedCount x t J) atTop (𝓝 (b-a))

theorem lawAt.ordered (h : lawAt x t) : Ordered x t := by
  intro a b hab J hl hu
  have hp (N : ℕ) : 0 ≤ dilation t N := by unfold dilation; positivity
  have hl' : Set.Ioo (-b) (-a) ⊆ reflect J := by
    intro y hy
    exact hl ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have hu' : reflect J ⊆ Set.Icc (-b) (-a) := by
    intro y hy
    obtain ⟨ha,hb⟩ := hu hy
    exact ⟨by linarith,by linarith⟩
  have he := (h a b hab _ (fun N => test_range hl hu x (hp N))).add
    (h _ _ (neg_lt_neg hab) _ (fun N => test_range hl' hu' x (hp N)))
  rw [show (b-a)/2+(-a- -b)/2=b-a by ring] at he
  unfold orderedCount
  simp_rw [add_div]
  exact he

theorem Ordered.center (h : Ordered x t) : Centered x t := by
  intro s hs
  have he := h (-s) s (by linarith) _ Set.Ioo_subset_Icc_self (Set.Subset.refl _)
  have hr : reflect (Set.Icc (-s) s) = Set.Icc (-s) s := by
    ext y
    simp only [reflect,Set.mem_ofPred_eq,Set.mem_Icc]
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  have hl (N : ℕ) (hn : 0 < N) : intervalHit x (dilation t N) (Set.Icc (-s) s) =
      fun w : ℕ => ∃ z : ℤ, |x*w-z| ≤ s*dilation t N := by
    ext w
    refine exists_congr fun z => ?_
    have hp := dilates_pos t hn
    constructor
    · rintro ⟨y,hy,hh⟩
      rw [hh,abs_mul,abs_of_pos hp]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr hy) hp.le
    intro hh
    exact ⟨_,abs_le.mp (by rw [abs_div,abs_of_pos hp]; exact (div_le_iff₀ hp).mpr hh),
      (div_mul_cancel₀ _ hp.ne').symm⟩
  have hh := he.div_const 2
  rw [show (s- -s)/2=s by ring] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  rw [orderedCount,hr,hl N hn,centered]
  ring

end Spectrum

end BeyondBox.Pairs
