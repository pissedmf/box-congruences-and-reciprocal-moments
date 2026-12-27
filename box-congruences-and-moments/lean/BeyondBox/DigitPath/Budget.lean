module

public import BeyondBox.DigitPath.Ticket

/-!
# Explicit truncation bounds and one-step conditional expectations
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


namespace Law

variable {ι : Type*}

/-- A computable truncation can be given independently of the convergence proof.
Only finite tail inequalities are needed. -/
def Tail (A : Law) (T : ι → Ticket) (trunc : ℕ → Finset ι) : Prop :=
  ∀ n (F : Finset ι), Disjoint F (trunc n) →
    (∑ i ∈ F, (A.Cost (T i):ℝ)) ≤ (1/2:ℝ)^n

variable (A : Law)

def future (t : Ticket) (v : Node) : ℚ :=
  if v.level ≤ t.depth then A.costAt t v (t.depth-v.level) else 0

def now (t : Ticket) (v : Node) : ℚ :=
  if v.level = t.depth then A.costAt t v 0 else 0

def forecast (T : ι → Ticket) (F : Finset ι) (v : Node) : ℚ :=
  (∑ i ∈ F, A.future (T i) v) / v.mass

variable {A} {v : Node} {j : ℕ} {T : ι → Ticket} {F G : Finset ι}

theorem root_future (A : Law) (t : Ticket) : A.future t root = A.Cost t := by
  simp [future,root,Cost]

theorem Legal.costAt_nonneg (h : A.Legal v) (t : Ticket) (k : ℕ) :
    0 ≤ A.costAt t v k := by
  induction k generalizing v with
  | zero =>
    rw [costAt]
    split
    · exact h.mass_pos.le
    exact le_rfl
  | succ k ih =>
    rw [costAt]
    exact sum_nonneg fun _ hj => ih (h.step hj)

theorem Legal.future_nonneg (h : A.Legal v) (t : Ticket) : 0 ≤ A.future t v :=
  by unfold future; split <;> [exact h.costAt_nonneg t _; exact le_rfl]

theorem Legal.now_nonneg (h : A.Legal v) (t : Ticket) : 0 ≤ A.now t v :=
  by unfold now; split <;> [exact h.costAt_nonneg t _; exact le_rfl]

theorem future_eq (A : Law) (t : Ticket) (v : Node) :
    A.future t v = A.now t v + ∑ j ∈ A.kids v, A.future t (A.child v j) := by
  rcases lt_trichotomy v.level t.depth with ht|ht|ht
  · rw [future,ite_eq_left ht.le,now,ite_eq_right ht.ne,zero_add,
      show t.depth-v.level = t.depth-(v.level+1)+1 by omega,costAt]
    apply sum_congr rfl
    intro j _
    rw [future,ite_eq_left (show (A.child v j).level ≤ t.depth from ht)]
    rfl
  · simp [future,now,child,ht]
  simp [future,now,child,ht.not_ge,ht.ne',show ¬ v.level + 1 ≤ t.depth by omega]

theorem Legal.future_le (h : A.Legal v) (t : Ticket) :
    A.future t v ≤ A.Cost t := by
  induction h with
  | root => exact (A.root_future t).le
  | @step v h j hj ih =>
    apply le_trans _ ih
    rw [future_eq A t v]
    exact (single_le_sum (fun _ hk => (h.step hk).future_nonneg t) hj).trans
      (le_add_of_nonneg_left (h.now_nonneg t))

theorem Legal.forecast_nonneg (h : A.Legal v) (T : ι → Ticket) (F : Finset ι) :
    0 ≤ A.forecast T F v :=
  div_nonneg (sum_nonneg fun _ _ => h.future_nonneg _) h.mass_pos.le

theorem Legal.forecast_mono (h : A.Legal v) (T : ι → Ticket) (he : F ⊆ G) :
    A.forecast T F v ≤ A.forecast T G v :=
  div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => h.future_nonneg _)) h.mass_pos.le

variable {i : ℕ} [DecidableEq ι]

theorem Legal.discount (h : A.Legal v) (T : ι → Ticket) (F G : Finset ι)
    (hmin : ∀ j ∈ A.kids v, A.forecast T F (A.child v i) ≤ A.forecast T F (A.child v j)) :
    (∑ k ∈ G, A.now (T k) v) / v.mass + A.forecast T F (A.child v i) ≤
      A.forecast T (G ∪ F) v := by
  have hu : v.mass * A.forecast T F (A.child v i) ≤
      ∑ k ∈ G ∪ F, ∑ j ∈ A.kids v, A.future (T k) (A.child v j) := by
    rw [← h.mass_sum,Finset.sum_mul,Finset.sum_comm]
    apply sum_le_sum
    intro j hj
    have hh := h.step hj
    rw [mul_comm]
    exact (le_div_iff₀ hh.mass_pos).mp
      ((hmin j hj).trans (hh.forecast_mono T subset_union_right))
  have hn : (∑ k ∈ G, A.now (T k) v) ≤ ∑ k ∈ G ∪ F, A.now (T k) v :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => h.now_nonneg _)
  change _ ≤ (∑ k ∈ G ∪ F, A.future (T k) v) / v.mass
  rw [le_div_iff₀ h.mass_pos,add_mul,div_mul_cancel₀ _ h.mass_pos.ne',
    mul_comm _ v.mass]
  conv_rhs => arg 2; ext k; rw [future_eq]
  rw [sum_add_distrib]
  exact add_le_add hn hu

variable {trunc : ℕ → Finset ι}

omit [DecidableEq ι] in
theorem Tail.control (ht : A.Tail T trunc) (h : A.Legal v) (n : ℕ) (F : Finset ι) :
    A.forecast T F v ≤ A.forecast T (trunc n) v + (1/2:ℚ)^n / v.mass := by
  let D := F \ trunc n
  have hd : (∑ i ∈ D, A.Cost (T i)) ≤ (1/2:ℚ)^n := by
    have hh := ht n D sdiff_disjoint
    apply Rat.cast_le (K:=ℝ) |>.mp
    push_cast
    exact hh
  unfold forecast
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ h.mass_pos.le
  have hf := sum_le_sum_of_subset_of_nonneg
    (show F ⊆ trunc n ∪ D by intro i hi; simp [D,hi])
    (fun i _ _ => h.future_nonneg (T i))
  rw [sum_union (show Disjoint (trunc n) D from sdiff_disjoint.symm)] at hf
  exact hf.trans (add_le_add le_rfl ((sum_le_sum (fun i _ => h.future_le (T i))).trans hd))

end Law

end BeyondBox.DigitPath
