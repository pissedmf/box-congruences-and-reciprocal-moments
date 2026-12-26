module

public import BeyondBox.Pairs.Total

/-!
# Independent lists within bins and the joint moment across bins
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

structure Experiment (ι : Type*) [Fintype ι] where
  α : ι → Type
  [fin : ∀ j, Fintype (α j)]
  bins : ∀ j, Bin (α j)
  count : ι → ℕ

attribute [instance] Experiment.fin

namespace Experiment

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (R : Experiment ι)

abbrev Sample := ∀ j, Fin (R.count j) → R.α j

def law : Law R.Sample :=
  Law.pi fun j => Law.pi fun _ : Fin (R.count j) => (R.bins j).law

def phi (w : R.Sample) (k : ℤ) : ℝ :=
  ∏ j, ∏ i, cos (k * (R.bins j).angle (w j i))

omit [DecidableEq ι] in
@[simp] theorem phi_neg (w : R.Sample) (k : ℤ) : R.phi w (-k) = R.phi w k := by
  simp [phi,neg_mul]

theorem identity (k : Freq) :
    R.law.avg (fun w => ∏ i, R.phi w (k i)) = ∏ j, (R.bins j).joint k ^ R.count j := by
  let f (j) (a : R.α j) := ∏ i, cos (k i * (R.bins j).angle a)
  have he (w : R.Sample) : (∏ i, R.phi w (k i)) = ∏ j, ∏ t, f j (w j t) := by
    unfold phi
    rw [prod_comm]
    exact prod_congr rfl fun j _ => prod_comm
  simp_rw [he]
  rw [law,Law.independent _ (fun j (x : Fin (R.count j) → R.α j) => ∏ t, f j (x t))]
  exact prod_congr rfl fun j _ => Law.draws _ _ (f j)

def weight (k : Freq) := |R.law.avg (fun w => ∏ i, R.phi w (k i))|

omit [DecidableEq ι] in
theorem joint_le (j : ι) (k : Freq) : |(R.bins j).joint k| ≤ 1 := by
  unfold Bin.joint
  refine (Law.abs_le _).trans ?_
  apply Law.bound
  intro a
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => abs_cos_le_one _

structure Effective (B : Band n) where
  index : Fin n ↪ ι
  many : ∀ j, 1.999*B.q ≤ R.count (index j)
  cancel : ∀ k, B.good k → ∀ j s, B.b j < |test k (sign s)| →
    |(R.bins (index j)).oscillation (test k (sign s))| ≤ allowance

variable {R} {B : Band n} (E : R.Effective B)
include E

theorem Effective.pointwise {k : Freq} (hk : B.good k) :
    R.weight k ≤ B.charge (B.pattern k) := by
  rw [weight,identity,abs_prod]
  simp only [abs_pow]
  refine (prod_le_prod_of_subset_of_le_one₀ (subset_univ (univ.image E.index))
    (fun _ _ => by positivity)
    (fun j _ _ => pow_le_one₀ (abs_nonneg _) (R.joint_le j k))).trans ?_
  rw [prod_image E.index.injective.injOn]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  exact saving (by_dimension _) (B.size hk i) B.pos (E.many i)
    ((R.bins _).via_signs (E.cancel k hk i))

theorem Effective.sum {s : Finset Freq} (hg : ∀ k ∈ s, B.good k) :
    ∑ k ∈ s, R.weight k ≤ casesOf n * B.cost :=
  B.total _ hg fun _ h => E.pointwise (hg _ h)

end Experiment

end BeyondBox.Pairs
