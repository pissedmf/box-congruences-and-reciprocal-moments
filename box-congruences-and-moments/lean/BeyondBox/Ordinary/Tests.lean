module

public import BeyondBox.Ordinary.Distances

/-!
# The linear functional on tests of the rescaled absolute difference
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

def observations (x : ℝ) (f : ℝ → ℝ) (N : ℕ) :=
  (∑ i ∈ index N, f (N*displacement x i))/N

def rule (x L : ℝ) (f : ℝ → ℝ) :=
  IntegrableOn f (Set.Icc 0 L) ∧
    Tendsto (observations x f) atTop (𝓝 (∫ y in Set.Icc 0 L, f y))

variable {f g : ℝ → ℝ}

theorem rule.add (hf : rule x L f) (hg : rule x L g) :
    rule x L (fun y => f y + g y) := by
  refine ⟨hf.1.add hg.1,?_⟩
  rw [integral_add hf.1 hg.1]
  unfold observations
  simp_rw [sum_add_distrib,add_div]
  exact hf.2.add hg.2

theorem rule.sub (hf : rule x L f) (hg : rule x L g) :
    rule x L (fun y => f y - g y) := by
  refine ⟨hf.1.sub hg.1,?_⟩
  rw [integral_sub hf.1 hg.1]
  unfold observations
  simp_rw [sum_sub_distrib,sub_div]
  exact hf.2.sub hg.2

def chunk (a c : ℝ) := (Set.Iic a).indicator fun _ => c

theorem chunk_rule (hc : Centered x 1) (hl : Light x) (ha : 0 ≤ a) (hb : a ≤ L) (c : ℝ) :
    rule x L (chunk a c) := by
  refine ⟨IntegrableOn.indicator integrableOn_const measurableSet_Iic,?_⟩
  have he : Set.Icc (0:ℝ) L ∩ Set.Iic a = Set.Icc 0 a := by
    ext y
    simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Iic]
    grind
  have ho : observations x (chunk a c) = fun N => mass N a x * c := by
    ext N
    rw [observations,mass,div_mul_eq_mul_div]
    congr 1
    simp only [chunk,Set.indicator,Set.mem_Iic,← sum_filter,sum_const,nsmul_eq_mul,distances]
  rw [ho,chunk,setIntegral_indicator measurableSet_Iic,he,setIntegral_const,
    volume_real_Icc,sub_zero,max_eq_left ha,smul_eq_mul]
  exact (distance_law hc hl ha).mul_const _

theorem obs_error (h : ∀ y ∈ Set.Icc 0 L, |f y-g y| ≤ ε)
    (hz : ∀ y, L < y → f y = g y) (x : ℝ) (N : ℕ) :
    |observations x f N - observations x g N| ≤ ε * mass N L x := by
  unfold observations mass
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),
    ← sum_sub_distrib,← mul_div_assoc,mul_comm ε,distances,← sum_boole,sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  split
  next he =>
    rw [one_mul]
    exact h _ ⟨mul_nonneg (by positivity) (abs_nonneg _),he⟩
  next he => rw [hz _ (lt_of_not_ge he),sub_self,abs_zero,zero_mul]

end Spectrum

end BeyondBox.Pairs
