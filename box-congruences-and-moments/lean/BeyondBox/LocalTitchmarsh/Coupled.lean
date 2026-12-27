module

public import BeyondBox.LocalTitchmarsh.Accounting
public import BeyondBox.MarkedComparison.Coupling

/-!
# A joint tuple law with matching records outside an explicit exceptional mass
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.MarkedComparison (coupling coupling_comm coupling_rows joint_nonneg
  joint_le_coupling coupling_failure)

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {μ ν : α → ℝ} {F D : Finset α} {K : α → β → ℝ} {J : α → γ → ℝ}
    {Q k s : ℕ} {V B z : ℝ}

def probabilityWeight (μ : α → ℝ) (a : α) := μ a / ∑ i, μ i

theorem probabilityWeight_mass (hμ : 0 < ∑ i, μ i) : ∑ i, probabilityWeight μ i = 1 := by
  unfold probabilityWeight
  rw [← sum_div, div_self hμ.ne']

/-- Both marginals are normalised by their own total masses. -/
structure Couples (μ ν : α → ℝ) (P : α → α → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ P a b
  first : ∀ a, ∑ b, P a b = probabilityWeight μ a
  second : ∀ b, ∑ a, P a b = probabilityWeight ν b

/-- Take R to be the relation of having one common record. This statement also permits
any test of tuples determined by a common record, such as a prescribed relative change. -/
theorem Budget.coupled (d : Budget k s Q V B z μ ν F D K J) (hs : 0 < s)
    (hex : ∃ q ∈ Ico Q (2 * Q), q.Coprime s) (hb : B ≤ 1) (hz : 8 * blockConstant k s * z ≤ 1)
    (hm : |(∑ a, ν a) - V * sigmaQ k s Q| ≤ Q * V * z) (R : α → α → Prop)
    (hrefl : ∀ a, R a a) (hmatch : ∀ a b c, 0 < K a c → 0 < K b c → R a b) :
    ∃ P : α → α → ℝ, Couples μ ν P ∧
      ∑ a, ∑ b, (if R a b then 0 else P a b) ≤
        B + (18 + 2 * blockConstant k s) * blockConstant k s * B * z := by
  obtain ⟨hu, hv, ht⟩ := d.probability hs hex hb hz hm
  have hx : ∀ a, 0 ≤ probabilityWeight μ a := fun a => div_nonneg (d.left a) hu.le
  have hy : ∀ a, 0 ≤ probabilityWeight ν a := fun a => div_nonneg (d.right a) hv.le
  have hx' := probabilityWeight_mass hu
  have hy' := probabilityWeight_mass hv
  have hp := d.primary.full_nonneg
  have hrow := d.primary.full_row
  have hR (a b) (c : β ⊕ α) (ha : 0 < fullRecord K F a c)
      (hb : 0 < fullRecord K F b c) : R a b := by
    cases c with
    | inl i => exact hmatch a b i ha hb
    | inr i =>
      have e₁ : a = i := by by_contra h; simp [fullRecord, h] at ha
      have e₂ : b = i := by by_contra h; simp [fullRecord, h] at hb
      rw [e₁, e₂]
      exact hrefl i
  refine ⟨coupling (probabilityWeight μ) (probabilityWeight ν) (fullRecord K F),
    ⟨fun a b => (joint_nonneg hx hy hp a b).trans (joint_le_coupling hx hy hx' hp hrow a b),
      coupling_rows hx hy hx' hy' hp hrow, ?_⟩, ?_⟩
  · intro b
    simp_rw [coupling_comm (probabilityWeight μ) (probabilityWeight ν)]
    exact coupling_rows hy hx hy' hx' hp hrow b
  · refine (coupling_failure hx hy hx' hy' hp hrow hR).trans ?_
    change lawTV _ μ ν ≤ _
    linarith only [(abs_le.mp ht).2]

end BeyondBox.LocalTitchmarsh
