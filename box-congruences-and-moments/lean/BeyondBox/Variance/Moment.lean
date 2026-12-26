module

public import BeyondBox.Variance.Squares

/-!
# Second moments about a prescribed center and probability bounds
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {f g : ℝ → ℝ} {m δ : ℝ}

instance law_finite : IsFiniteMeasure law :=
  ⟨by rw [law,Measure.restrict_apply_univ]; finiteness⟩

theorem law_real (E : Set ℝ) : law.real E = volume.real (E ∩ Set.Ico 0 1) := by
  rw [law,Measure.real,Measure.real,Measure.restrict_apply' measurableSet_Ico]

theorem avg_sub (hf : Good f) (hg : Good g) :
    avg (fun x => f x - g x) = avg f - avg g := integral_sub hf.int hg.int

theorem Good.sq (hf : Good f) : Good fun x => (f x)^2 := by
  simp_rw [pow_two]
  exact hf.mul hf

def moment (f : ℝ → ℝ) (m : ℝ) := avg (fun x => (f x - m)^2)

theorem identity (hf : Good f) (m : ℝ) :
    moment f m = avg (fun x => (f x)^2) - m^2 + 2*m*(m-avg f) := by
  have he : (fun x => (f x-m)^2) = fun x => (f x)^2 - (2*m*f x - m^2) :=
    funext fun _ => by ring
  rw [moment,he,avg_sub hf.sq (((good_const _).mul hf).sub (good_const _)),
    avg_sub ((good_const _).mul hf) (good_const _),avg_const,avg_mul]
  ring

theorem markov (hf : Good f) (hn : ∀ x, 0 ≤ f x) (hd : 0 < δ) {E : Set ℝ}
    (h : ∀ x ∈ E, δ ≤ f x) : law.real E ≤ avg f / δ := by
  apply le_trans (measureReal_mono (show E ⊆ {x | δ ≤ f x} from fun _ hx => h _ hx))
  rw [le_div_iff₀ hd,mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hn) hf.int δ

theorem chebyshev (hf : Good f) (hd : 0 < δ) {E : Set ℝ}
    (h : ∀ x ∈ E, δ ≤ |f x-m|) : law.real E ≤ moment f m / δ^2 := by
  apply markov (hf.sub (good_const m)).sq (fun _ => sq_nonneg _) (by positivity)
  exact fun x hx => by simpa using pow_le_pow_left₀ hd.le (h x hx) 2

variable {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℝ} {p : ℝ}

theorem second (hf : ∀ i ∈ s, Good (F i)) {D : ι → ι → ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ s, avg (fun x => F i x * F j x) ≤ p^2 + D i j) :
    avg (fun x => (∑ i ∈ s, F i x)^2) ≤ (s.card * p)^2 + ∑ i ∈ s, ∑ j ∈ s, D i j := by
  simp_rw [sq (∑ _i ∈ s, _),sum_mul_sum]
  rw [avg_sum (F := fun i => fun x => ∑ j ∈ s, F i x * F j x)
    (fun i hi => good_sum (F := fun j => fun x => F i x * F j x)
      (fun j hj => (hf i hi).mul (hf j hj)))]
  trans ∑ i ∈ s, ∑ j ∈ s, (p^2 + D i j)
  · refine sum_le_sum fun i hi => ?_
    rw [avg_sum (F := fun j => fun x => F i x * F j x)
      (fun j hj => (hf i hi).mul (hf j hj))]
    exact sum_le_sum (h i hi)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Variance

end BeyondBox.Pairs
