module

public import BeyondBox.Targets.Geometric

/-!
# Harmonic bounds on the frequencies divisible by a fixed divisor
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Thin
open scoped Topology

namespace Targets

variable {a z : ℤ} {q h i j k d m n u v : ℕ} {x y A B C X ε ρ η θ δ H : ℝ} {r : ℚ}

def height (q : ℕ) := 4 * log (1+(q:ℝ))

theorem hp (q : ℕ) : 0 ≤ height q :=
  mul_nonneg (by norm_num) (log_nonneg (by simp))

def indices (q d : ℕ) := (Ico 1 q).filter (d ∣ ·)

private theorem small (hd : 0 < d) (q : ℕ) :
    ∑ h ∈ indices q d, (d:ℝ)*((q:ℝ)/h) ≤ (q:ℝ)*(2*log (1+q)) := by
  let f := fun i : ℕ => i/d-1
  have hi {i} (hh : i ∈ indices q d) : d*(1+f i) = i ∧ f i ∈ range q := by
    obtain ⟨hl,hr⟩ := mem_filter.mp hh
    obtain ⟨hu,hv⟩ := mem_Ico.mp hl
    have he := Nat.mul_div_cancel' hr
    have hm : i/d ≠ 0 := by intro h; rw [h,mul_zero] at he; omega
    have hs := Nat.div_le_self i d
    refine ⟨?_,mem_range.mpr (by unfold f; omega)⟩
    rw [show 1+f i = i/d from Nat.add_sub_of_le (Nat.one_le_iff_ne_zero.mpr hm),he]
  have hj : Set.InjOn f (indices q d) := by
    intro i h₁ j h₂ he
    exact (hi h₁).1.symm.trans ((congrArg (fun t => d*(1+t)) he).trans (hi h₂).1)
  have hs : (indices q d).image f ⊆ range q :=
    image_subset_iff.mpr (fun _ h => (hi h).2)
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (1:ℝ)/(1+i))
    hs (by intros; positivity)
  rw [sum_image hj] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht.trans (harmonic q)) (Nat.cast_nonneg q))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl (fun i hh => by
    have he : (i:ℝ) = d*(1+(f i:ℝ)) := by exact_mod_cast (hi hh).1.symm
    rw [he]
    field_simp))

theorem step (hd : 0 < d) (hv : d ∣ q) :
    ∑ h ∈ indices q d, (d:ℝ)*weight q h ≤ (q:ℝ)*height q := by
  have hi {i} (hh : i ∈ indices q d) : q-i ∈ indices q d ∧ q-(q-i) = i := by
    obtain ⟨hl,hr⟩ := mem_filter.mp hh
    have := mem_Ico.mp hl
    exact ⟨mem_filter.mpr ⟨mem_Ico.mpr (by omega),Nat.dvd_sub hv hr⟩,by omega⟩
  have he : ∑ h ∈ indices q d, (d:ℝ)*((q:ℝ)/(q-h:ℕ)) =
      ∑ h ∈ indices q d, (d:ℝ)*((q:ℝ)/h) :=
    sum_bij' (fun i _ => q-i) (fun i _ => q-i)
      (fun _ hh => (hi hh).1) (fun _ hh => (hi hh).1) (fun _ hh => (hi hh).2)
      (fun _ hh => (hi hh).2) (fun _ _ => rfl)
  simp only [weight,mul_add,sum_add_distrib,he,height]
  linarith [small hd q]

theorem total (q : ℕ) :
    ∑ h ∈ Ico 1 q, weight q h ≤ (q:ℝ)*height q := by
  simpa [indices] using step (by decide : 0 < 1) (one_dvd q)

theorem gcd_total (hq : 0 < q) :
    ∑ h ∈ Ico 1 q, (q.gcd h:ℝ)*weight q h ≤
      q.divisors.card*((q:ℝ)*height q) := by
  have hl (h) (_hh : h ∈ Ico 1 q) :
      (q.gcd h:ℝ)*weight q h ≤ ∑ d ∈ q.divisors, if d ∣ h then (d:ℝ)*weight q h else 0 := by
    have ht := single_le_sum (s := q.divisors)
      (f := fun d => if d ∣ h then (d:ℝ)*weight q h else 0)
      (fun d _ => by split; exact mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _ _); exact le_rfl)
      (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q h,hq.ne'⟩)
    rwa [ite_eq_left (Nat.gcd_dvd_right q h)] at ht
  refine (sum_le_sum hl).trans ?_
  rw [sum_comm]
  have ht := sum_le_sum (s := q.divisors) fun d hd =>
    step (Nat.pos_of_mem_divisors hd) (Nat.mem_divisors.mp hd).1
  simpa only [indices,sum_filter,sum_const,nsmul_eq_mul] using ht

end Targets

end BeyondBox.Pairs
