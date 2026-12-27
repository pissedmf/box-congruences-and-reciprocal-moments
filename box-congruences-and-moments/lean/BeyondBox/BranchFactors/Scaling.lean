module

public import BeyondBox.BranchFactors.Cover
public import BeyondBox.BranchFactors.Shell
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The rational product formula for a discriminant correction
-/

@[expose] public section

noncomputable section

section

open Finset Real
open scoped Classical

namespace BeyondBox.BranchFactors

variable {a b : ℕ} {S : Finset ℕ}

private theorem prod_pow_rpow {ι : Type*} (T : Finset ι) (f : ι → ℝ)
    (h : ∀ i, 0 ≤ f i) (ω : ℝ) :
    (∏ i ∈ T, f i)^ω = ∏ i ∈ T, (f i)^ω := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [prod_insert hi,prod_insert hi,mul_rpow (h i)
      (prod_nonneg (fun j _ => h j)),ih]

theorem factorization_power (ha : 0 < a) (hs : a.primeFactors ⊆ S) (ω : ℝ) :
    (a:ℝ)^ω = ∏ p ∈ S, (p:ℝ) ^ ((a.factorization p : ℝ) * ω) := by
  have h : (a:ℝ) = ∏ p ∈ S, (p:ℝ) ^ a.factorization p := by
    have he := Nat.prod_primeFactors_pow_factorization ha.ne'
    have hg : a = ∏ p ∈ S, p ^ a.factorization p := by
      refine he.trans (prod_subset hs ?_)
      intro p _ hp
      have h0 : a.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      rw [h0,pow_zero]
    exact_mod_cast hg
  rw [h,prod_pow_rpow _ _ (by intros; positivity)]
  exact prod_congr rfl (fun p _ => (rpow_natCast_mul (Nat.cast_nonneg p) _ _).symm)

def localRatio (a b : ℕ) (ω : ℝ) (p : ℕ) :=
  (p:ℝ) ^ (ω * ((a.factorization p:ℝ) - b.factorization p))

theorem ratio_power (ha : 0 < a) (hb : 0 < b)
    (hs : a.primeFactors ⊆ S) (ht : b.primeFactors ⊆ S)
    (hp : ∀ p ∈ S, p.Prime) (ω : ℝ) :
    ((a:ℝ)/b)^ω = ∏ p ∈ S, localRatio a b ω p := by
  rw [div_rpow (by positivity) (by positivity),factorization_power ha hs,
    factorization_power hb ht,← prod_div_distrib]
  refine prod_congr rfl fun p h => ?_
  rw [localRatio,mul_comm ω,sub_mul,rpow_sub (Nat.cast_pos.mpr (hp p h).pos)]

theorem Cover.Q_product {ι τ : Type*} [Fintype ι] {A : Reduced τ} {m B : ℕ}
    (G : Cover A ι m B) (t : τ) :
    let N := G.branch.delta (G.f t)
    G.Q t = ∏ p ∈ N.primeFactors ∪ (G.disc t).primeFactors,
      (p:ℝ)^((N.factorization p:ℝ) - (G.disc t).factorization p) := by
  let N := G.branch.delta (G.f t)
  let S := N.primeFactors ∪ (G.disc t).primeFactors
  have hp : ∀ p ∈ S, p.Prime := by
    intro p h
    rcases mem_union.mp h with h|h <;> exact Nat.prime_of_mem_primeFactors h
  simpa only [rpow_one,localRatio,one_mul,Cover.Q] using
    ratio_power (G.branch.delta_pos (G.pos t)) (G.dpos t) subset_union_left
      subset_union_right hp 1

end BeyondBox.BranchFactors

end

/-!
## Real scaling of the branch region
-/

section

open Finset Real MeasureTheory
open scoped Classical

namespace BeyondBox.BranchFactors

variable {B : ℕ} {f : ℝ × ℝ → ℝ}

/-- Integral homogeneity gives the two-dimensional scaling exponent for the
entire plane. -/
theorem region_scale (h : Homogeneous f B) (hb : 0 < B) {c : ℝ} (hc : 0 < c) :
    volume.real (region (fun x => c * f x)) =
      (c ^ (2/(B:ℝ)))⁻¹ * volume.real (region f) := by
  let r := c ^ (1/(B:ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hb' : 0 < (B:ℝ) := Nat.cast_pos.mpr hb
  have hrB : r^B = c := by
    unfold r
    rw [← rpow_mul_natCast hc.le,div_mul_cancel₀ _ hb'.ne',rpow_one]
  have he : region (fun x => c * f x) = (r • ·) ⁻¹' region f := by
    ext x
    change (0 < |c * f x| ∧ |c * f x| ≤ 1) ↔
      (0 < |f (r*x.1,r*x.2)| ∧ |f (r*x.1,r*x.2)| ≤ 1)
    rw [h,hrB,Prod.mk.eta]
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  have hr₂ : r^2 = c^(2/(B:ℝ)) := by
    unfold r
    rw [← rpow_two,← rpow_mul hc.le]
    ring_nf
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [measureReal_def,he,Measure.addHaar_preimage_smul (volume : Measure (ℝ × ℝ)) hr.ne',hdim,hr₂,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),abs_of_pos (by positivity)]
  rfl

end BeyondBox.BranchFactors

end
