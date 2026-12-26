module

public import BeyondBox.Pairs.Cross

/-!
# A uniform sixteenth moment on any finite frequency band
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

open Octet

namespace Experiment

variable {R : Experiment ι} {B : Band n} {s : Finset ℤ} {a : ℤ → ℂ} {C : ℝ}

def filterCoeff (R : Experiment ι) (a : ℤ → ℂ) (w : R.Sample) (k : ℤ) :=
  a k * (R.phi w k : ℂ)

omit [DecidableEq ι] in
theorem filtered (w : R.Sample) (t : Match) :
    cross (R.filterCoeff a w) t = cross a t * ∏ i, R.phi w (merge t i) := by
  let p (u : Octet) := ∏ i, R.phi w (u i)
  have hp (v : Octet) : coeff (R.filterCoeff a w) v = coeff a v * (p v:ℂ) := by
    simp only [coeff,filterCoeff,prod_mul_distrib,p,Complex.ofReal_prod]
  rw [cross,hp,hp,map_mul,Complex.conj_ofReal,Fintype.prod_sum_type]
  simp only [merge,Sum.elim_inl,Sum.elim_inr,phi_neg]
  change (coeff a t.1 * (p t.1:ℂ) * ((starRingEnd ℂ) (coeff a t.2) * (p t.2:ℂ))).re =
    cross a t * (p t.1 * p t.2)
  rw [mul_mul_mul_comm,← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,cross]

theorem cross_bound (ha : ∀ k ∈ s, ‖a k‖ ≤ C) {t : Match} (ht : t ∈ pairs s) :
    R.law.avg (fun w => cross (R.filterCoeff a w) t) ≤ C^16 * R.weight (merge t) := by
  simp_rw [filtered]
  rw [Law.mul,weight]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (cross_le ha ht) (abs_nonneg _))

def localized (B : Band n) (s : Finset ℤ) : Prop :=
  ∀ k ∈ s, |(k:ℝ)| ≤ B.H ∧ ∀ j, B.b j < |(k:ℝ)|

variable (E : R.Effective B)
include E

theorem Effective.energy_bound (hs : localized B s) (ha : ∀ k ∈ s, ‖a k‖ ≤ C) :
    R.law.avg (fun w => ∑ t ∈ pairs s, cross (R.filterCoeff a w) t) ≤
      C^16 * (casesOf n * B.cost) := by
  have hh : ∀ k ∈ (pairs s).image merge, B.good k := by
    intro k hk
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hk
    exact merged ht hs
  rw [Law.sum]
  refine (sum_le_sum (fun _ ht => cross_bound (R := R) ha ht)).trans ?_
  rw [← mul_sum,← sum_image Octet.injective.injOn]
  exact mul_le_mul_of_nonneg_left (E.sum hh) (by positivity)

theorem Effective.moment (x : R.Sample → ℝ) (hs : localized B s)
    (ha : ∀ k ∈ s, ‖a k‖ ≤ C) :
    R.law.avg (fun w => ‖poly s (R.filterCoeff a w) (x w)‖^16) ≤
      20*B.H * (C^16 * (casesOf n * B.cost)) := by
  have hu (w : R.Sample) := uniform s (R.filterCoeff a w) (x w)
  simp_rw [energy] at hu
  refine (R.law.mono hu).trans ?_
  rw [Law.mul]
  have h₀ : 0 ≤ casesOf n := (cases_pos _).le
  have h₁ := B.large
  refine (mul_le_mul_of_nonneg_left (E.energy_bound hs ha) (Nat.cast_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_right (amount B.large (fun k h => (hs k h).1))
    (by unfold Band.cost; positivity)

end Experiment

end BeyondBox.Pairs
