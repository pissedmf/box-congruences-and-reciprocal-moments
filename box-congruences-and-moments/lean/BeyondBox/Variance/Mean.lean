module

public import BeyondBox.Arc.Periods
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Averages of bounded functions of the coefficient
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

def law := (volume : Measure ℝ).restrict (Set.Ico 0 1)

def avg (f : ℝ → ℝ) := ∫ x, f x ∂law

def Good (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ a, ∀ x, |f x| ≤ a

variable {f g : ℝ → ℝ}

theorem Good.interval (h : Good f) (a b : ℝ) : IntervalIntegrable f volume a b := by
  obtain ⟨hf,c,hc⟩ := h
  exact (intervalIntegrable_const (c := c)).mono_fun' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using hc x)

theorem Good.int (h : Good f) : Integrable f law := by
  exact (h.interval 0 1).1.congr_set_ae Ico_ae_eq_Ioc

theorem good_const (c : ℝ) : Good fun _ => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem Good.shift (h : Good f) (d : ℝ) : Good fun x => f (x+d) := by
  obtain ⟨hf,c,hc⟩ := h
  exact ⟨hf.comp (measurable_id.add_const d),c,fun x => hc _⟩

theorem Good.mul (h : Good f) (k : Good g) : Good fun x => f x * g x := by
  obtain ⟨hf,c,hc⟩ := h
  obtain ⟨hg,b,hb⟩ := k
  refine ⟨hf.mul hg,c*b,fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hc x) (hb x) (abs_nonneg _) ((abs_nonneg _).trans (hc x))

theorem Good.sub (h : Good f) (k : Good g) : Good fun x => f x - g x := by
  obtain ⟨hf,c,hc⟩ := h
  obtain ⟨hg,b,hb⟩ := k
  exact ⟨hf.sub hg,c+b,fun x => (abs_sub _ _).trans (add_le_add (hc x) (hb x))⟩

theorem good_sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, Good (F i)) :
    Good fun x => ∑ i ∈ s, F i x := by
  choose! c hc using fun i hi => (h i hi).2
  exact ⟨Finset.measurable_fun_sum _ fun i hi => (h i hi).1,∑ i ∈ s, c i,
    fun x => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => hc i hi x)⟩

theorem avg_interval (f : ℝ → ℝ) : avg f = ∫ x in (0:ℝ)..1, f x := by
  rw [avg,law,intervalIntegral.integral_of_le zero_le_one,integral_Ico_eq_integral_Ioc]

theorem avg_shift (h : Function.Periodic f 1) (d : ℝ) :
    avg (fun x => f (x+d)) = avg f := by
  rw [avg_interval,avg_interval,intervalIntegral.integral_comp_add_right,zero_add,add_comm 1]
  simpa using h.intervalIntegral_add_eq d 0

theorem avg_const (c : ℝ) : avg (fun _ => c) = c := by
  simp [avg_interval,intervalIntegral.integral_const]

theorem avg_mono (h : Good f) (k : Good g) (l : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  integral_mono h.int k.int l

theorem avg_sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, Good (F i)) :
    avg (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, avg (F i) :=
  integral_finsetSum s fun i hi => (h i hi).int

theorem avg_mul (f : ℝ → ℝ) (c : ℝ) : avg (fun x => c * f x) = c * avg f :=
  integral_const_mul c f

end Variance

end BeyondBox.Pairs
