module

public import BeyondBox.LocalTitchmarsh.Observation
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The simultaneous local count and the joint law
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open Filter

/-- A bound for every simultaneous choice of subboxes yields a sum of genuine suprema,
even when no extremal choice exists. -/
theorem sum_choice_sup {ι τ : Type*} [Nonempty τ] (Q : Finset ι) (f : ι → τ → ℝ) {E : ℝ}
    (h : ∀ g : ι → τ, ∑ q ∈ Q, f q (g q) ≤ E) :
    ∑ q ∈ Q, ⨆ J, f q J ≤ E := by
  induction Q using Finset.induction_on generalizing E with
  | empty =>
    obtain ⟨j⟩ := ‹Nonempty τ›
    simpa using h (fun _ => j)
  | @insert q Q hq ih =>
    rw [sum_insert hq, ← le_sub_iff_add_le]
    apply ciSup_le
    intro J
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine ih fun g => ?_
    have hJ := h (fun i => if i = q then J else g i)
    rw [sum_insert hq, ite_eq_left (Eq.refl q)] at hJ
    rw [le_sub_iff_add_le, add_comm]
    have h' : ∑ i ∈ Q, f i (if i = q then J else g i) = ∑ i ∈ Q, f i (g i) := by
      apply sum_congr rfl
      intro i hi
      have hiq : i ≠ q := by rintro rfl; exact hq hi
      simp [hiq]
    rw [h'] at hJ
    exact hJ

/-- Uniform bounds for finite sets of labels pass to the absolute sum over every label.
This covers unbounded vectors of prime exponents. -/
theorem sum_tsum_of_finite {ι γ : Type*} (Q : Finset ι) (f : ι → γ → ℝ) {E : ℝ}
    (hf : ∀ q z, 0 ≤ f q z)
    (h : ∀ A : Finset γ, ∑ q ∈ Q, ∑ z ∈ A, f q z ≤ E) :
    ∑ q ∈ Q, ∑' z, f q z ≤ E := by
  have hs (q : ι) (hq : q ∈ Q) : Summable (f q) := by
    refine summable_of_sum_le (hf q) (c := E) fun A => ?_
    exact (single_le_sum (f := fun i => ∑ z ∈ A, f i z)
      (fun i _ => sum_nonneg fun z _ => hf i z) hq).trans (h A)
  exact le_of_tendsto (tendsto_finsetSum (f := fun q (A : Finset γ) => ∑ z ∈ A, f q z)
    (a := fun q => ∑' z, f q z) Q fun q hq => (hs q hq).hasSum) (Eventually.of_forall h)

variable {α β γ τ : Type*} [Fintype α] [Fintype β] [Nonempty τ]
  {μ ν : α → ℝ} {m : α → ℕ} {label : α → γ}
  {F : Finset α} {K : (ℕ → τ) → α → β → ℝ}
  {Q : Finset ℕ} {box : τ → α → Prop} {W : ℕ → τ → γ → ℝ} {E U : ℝ}

/-- Subboxes may be chosen independently for every modulus. The transition kernel
may then depend on the entire family of subboxes. All labels are tested simultaneously. -/
theorem joint_classes
    (hK : ∀ g, Success (K g) F)
    (hread : ∀ g, ∃ decode : β → Option (ℕ × γ),
      ∀ a b, K g a b ≠ 0 → decode b = observe m (fun q => box (g q)) label a)
    (hjoint : ∀ g, recordNorm (fullRecord (K g) F) μ ν ≤ E)
    (hmodel : ∀ q ∈ Q, ∀ J : τ, ∀ A : Finset γ,
      ∑ z ∈ A, |(∑ a, if m a = q ∧ box J a ∧ label a = z then ν a else 0) - W q J z| ≤ U) :
    ∑ q ∈ Q, ⨆ J : τ, ∑' z, |(∑ a, if m a = q ∧ box J a ∧ label a = z then μ a else 0)
      - W q J z| ≤ E + Q.card * U := by
  apply sum_choice_sup
  intro g
  obtain ⟨decode, hd⟩ := hread g
  apply sum_tsum_of_finite _ _ (fun _ _ => abs_nonneg _)
  intro A
  let x := atom μ m (fun q => box (g q)) label
  let y := atom ν m (fun q => box (g q)) label
  calc
    _ ≤ ∑ q ∈ Q, ∑ z ∈ A, (|x q z - y q z| + |y q z - W q (g q) z|) :=
      sum_le_sum fun q _ => sum_le_sum fun z _ => abs_sub_le _ _ _
    _ = (∑ q ∈ Q, ∑ z ∈ A, |x q z - y q z|) +
        (∑ q ∈ Q, ∑ z ∈ A, |y q z - W q (g q) z|) := by simp only [sum_add_distrib]
    _ ≤ E + Q.card * U := by
      refine add_le_add ((atom_contraction μ ν (hK g) decode hd Q A).trans (hjoint g)) ?_
      simpa only [y, atom, sum_const, nsmul_eq_mul] using sum_le_sum (s := Q) fun q hq =>
        hmodel q hq (g q) A

/-- Forgetting the labels gives the scalar count with the same outer-box error. -/
theorem local_count {T : ℕ → τ → ℝ}
    (hK : ∀ g, Success (K g) F)
    (hread : ∀ g, ∃ decode : β → Option (ℕ × Unit),
      ∀ a b, K g a b ≠ 0 → decode b = observe m (fun q => box (g q)) (fun _ => ()) a)
    (hjoint : ∀ g, recordNorm (fullRecord (K g) F) μ ν ≤ E)
    (hmodel : ∀ q ∈ Q, ∀ J, |(∑ a, if m a = q ∧ box J a then ν a else 0) - T q J| ≤ U) :
    ∑ q ∈ Q, ⨆ J : τ, |(∑ a, if m a = q ∧ box J a then μ a else 0) - T q J| ≤
      E + Q.card * U := by
  apply sum_choice_sup
  intro g
  obtain ⟨decode, hd⟩ := hread g
  have hc := (atom_contraction μ ν (hK g) decode hd Q {()}).trans (hjoint g)
  simp only [atom, sum_singleton, and_true] at hc
  have hs := sum_le_sum (s := Q) fun q hq => hmodel q hq (g q)
  rw [sum_const, nsmul_eq_mul] at hs
  refine le_trans ?_ (add_le_add hc hs)
  rw [← sum_add_distrib]
  exact sum_le_sum fun q _ => abs_sub_le _ _ _

end BeyondBox.LocalTitchmarsh
