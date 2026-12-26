module

public import BeyondBox.Ordinary.Continuous

/-!
# Ordinary Poissonian pairs and excess at order four on the same set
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

open Correlation Cantor

theorem Ordinary.two (h : Ordinary x) (f : ℝ → ℝ → ℝ)
    (hc : Continuous (fun y => f 0 y)) (hs : ∀ a b, f a b = f b a)
    (ht : ∀ a b t, f (a+t) (b+t) = f a b)
    (hb : ∃ B, ∀ y, B < y → f 0 y = 0) :
    Tendsto (fun N : ℕ => (∑ i ∈ index N,
      f (N*point x i.1) (N*point x i.2)) / N) atTop (𝓝 (∫ y in Set.Ici 0, f 0 y)) := by
  have he (a b : ℝ) : f 0 |b-a| = f a b := by
    rcases le_total a b with hh | hh
    · rw [abs_of_nonneg (sub_nonneg.mpr hh),← ht 0 (b-a) a,zero_add,sub_add_cancel]
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hh),← ht 0 (a-b) b,zero_add,
      sub_add_cancel,hs]
  refine (h _ hc hb).congr (fun N => ?_)
  unfold observations
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [displacement,← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),← abs_mul,mul_sub]
  simp only [he,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N)]

def simultaneous (x : ℝ) :=
  x ∈ coefficients 2 ∧ Ordinary x ∧ (∀ s : ℝ, 0 < s → s < 6/5 → lawAt x s) ∧
  excess 2 3 x ∧ ∀ k : ℕ, 5 ≤ k → unbounded 2 k x

theorem simultaneous_dim : dimH {x | simultaneous x} = 3/4 := by
  let F : Cantor.Family := ⟨2,le_rfl⟩
  have he : ENNReal.ofReal (Cantor.exponent F.d) = 3/4 := by
    norm_num [F,Cantor.exponent,ENNReal.ofReal_div_of_pos]
  rw [← he]
  refine F.full_dimension (fun _ hx => hx.1) ?_
  filter_upwards [F.members,all_scales F rfl,light_addresses F rfl] with y hy hc hl hu
  have ha := hy hu
  have h (s : ℝ) (hs : 0 < s) (hs' : s < 6/5) := (hc hu s hs hs').law hs
  exact ⟨ha,ordinary (h 1 zero_lt_one (by norm_num)).center (hl hu),h,
    recurs.fourth ha.2.2,fun _ => recurs.higher ha.2.2⟩

theorem simultaneous_result :
    ∃ E ⊆ Set.Ioo (0:ℝ) 1, dimH E = 3/4 ∧ ∀ x ∈ E,
      Regular x ∧ Ordinary x ∧ (∀ s : ℝ, 0 < s → s < 6/5 → Centered x s) ∧
      excess 2 3 x ∧ ∀ k : ℕ, 5 ≤ k → unbounded 2 k x := by
  refine ⟨{x | simultaneous x},fun _ h => h.1.1,simultaneous_dim,?_⟩
  rintro x ⟨hx,ho,hl,he⟩
  exact ⟨hx.2.1,ho,fun s hs hh => (hl s hs hh).center,he⟩

end Spectrum

end BeyondBox.Pairs
