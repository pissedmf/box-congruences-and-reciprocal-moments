module

public import BeyondBox.SpecializationFields.Counted
public import BeyondBox.SpecializationFields.Model
public import BeyondBox.SpecializationFields.Windows
public import BeyondBox.SpecializationFields.Union
public import BeyondBox.SpecializationFields.Action

/-!
# Simultaneous comparison of two specialization families
-/

@[expose] public section

noncomputable section

open Finset Filter Real BoxMoments.Geometry BeyondBox.BranchFactors
open scoped Classical

namespace BeyondBox.SpecializationFields

variable {τ υ κ ι ι' : Type*} [Fintype ι] [Fintype ι'] {m B : ℕ}
    {A : Reduced τ} {A' : Reduced υ} {f : τ → κ} {g : υ → κ} {d : κ → ℕ}
    {Z : Cover A ι m B} {Z' : Cover A' ι' m B}
    {N : Counted f d B} {N' : Counted g d B} {pairs : Datum → Prop}

theorem equivalent_fields (N : Counted f d B) (N' : Counted g d B)
    (hB : 0 < B) (e : τ ≃ υ) (he : ∀ x, g (e x) = f x)
    (hc : ∀ k, N.connected k ↔ N'.connected k) (X : ℝ) (hx : 1 ≤ X) :
    N.fields X = N'.fields X := by
  apply image_eq_of_equivalent e _ he
  intro x
  rw [N.mem_points hB hx,N'.mem_points hB hx,he,hc]

theorem Counted.bound (N : Counted f d B) (hd : ∀ x, d (f x) = Z.disc x) :
    ∀ᶠ t : ℝ in atTop, ∀ x ∈ N.params t, (Z.disc x : ℝ) ≤ t ^ B := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  intro x hx
  rw [← hd]
  exact ((N.mem t ht x).mp hx).2

theorem common_support (Z : Cover A ι m B) (Z' : Cover A' ι' m B)
    (d : κ → ℕ) (hd : ∀ x, d (f x) = Z.disc x) (hd' : ∀ y, d (g y) = Z'.disc y) :
    ∃ (bad : Finset ℕ) (ram : κ → Finset ℕ), 0 < supportProduct bad ∧
      (∀ x, BranchSupport bad (ram (f x)) (A.F x)) ∧
      (∀ y, BranchSupport bad (ram (g y)) (A'.F y)) := by
  let bad := Z.bad.primeFactors ∪ Z'.bad.primeFactors
  let q := contactsOfLabels Z (bad := bad) subset_union_left f d hd
  let q' := contactsOfLabels Z' (bad := bad) subset_union_right g d hd'
  refine ⟨bad,fun k => ramified bad (d k),?_,q.supported,q'.supported⟩
  apply prod_pos
  intro p hp
  rcases mem_union.mp hp with h|h <;> exact Nat.pos_of_mem_primeFactors h

variable {K : Type*} [Field K] [CharZero K] {r : ℕ} {F G : SplitForm K r}
    {A₀ : PrimitiveChart F A.h A.F} {A₁ : PrimitiveChart G A'.h A'.F}

/-- Equal degrees of the reduced forms, including the cubic case.
Inequivalence means the degree-one components would imply False. -/
theorem equal_degree_intersection (Z : Cover A ι m B) (Z' : Cover A' ι' m B)
    (hd : ∀ x, d (f x) = Z.disc x) (hd' : ∀ y, d (g y) = Z'.disc y)
    {U : ℝ → Finset τ} {V : ℝ → Finset υ} {C D C' D' : ℝ}
    (p : ParameterEstimates N A U C D (saving m B))
    (p' : ParameterEstimates N' A' V C' D' (saving m B))
    (hr : 3 ≤ r) (hb : HeathBrown F G)
    (E : RationalSchemes A₀ A₁ f g (fun _ _ => False)) :
    Upper (fun X => (N.fields X ∩ N'.fields X).card) ((2 - saving m B) / B) := by
  obtain ⟨bad,ram,hb₀,hl,hr'⟩ := common_support Z Z' d hd hd'
  have hp := scaled_pairs hr hb (E.toIsom hr) hb₀ hl hr' p.retained p'.retained (saving_le m B)
  have hB : (0 : ℝ) < B := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) Z.branch.hyperbolic)
  exact (common_fields p.discard p'.discard hp).power hB

omit [CharZero K] in
/-- At unequal branch degrees the middle windows have disjoint images.
Only the first cover needs a small-height and radical cutoff. -/
theorem larger_degree_intersection (Z : Cover A ι m B) (Z' : Cover A' ι' m B)
    (N : Counted f d B) (N' : Counted g d B)
    (hd : ∀ x, d (f x) = Z.disc x) (hd' : ∀ y, d (g y) = Z'.disc y)
    (hv : Truncated pairs) (M : Models pairs A) (M' : Models pairs A')
    (A₀ : PrimitiveChart F A.h A.F) (hr : A'.r < A.r) :
    Saving (2 / B) (fun X => (N.fields X ∩ N'.fields X).card) := by
  obtain ⟨bad,ram,hb₀,hl,hr'⟩ := common_support Z Z' d hd hd'
  let δ := rho A.r
  have hδ : 0 < δ := rho_pos (by omega)
  have hδ' : δ ≤ 1/1000 := by
    have hr' : (1:ℝ) ≤ A.r := Nat.one_le_cast.mpr (by omega)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let σ := min δ (δ * ((B : ℝ) / m - 2) / 2)
  have hq := mul_pos hδ (sub_pos.mpr Z.hyperbolic)
  have hσ : 0 < σ := lt_min hδ (half_pos hq)
  have hs : σ ≤ δ := min_le_left _ _
  have hg : σ < δ * ((B : ℝ) / m - 2) :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hq)
  have d₁ := middle_tail A₀ Z hv M hδ hδ' hs hg (N.bound hd)
  have d₂ := ceiling_tail Z' hv M' hδ (by linarith : σ < 2) hg (N'.bound hd')
  have h := window_intersection hr hb₀ hl hr'
    (Eventually.of_forall (fun t x hx => ⟨(mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2.1⟩))
    (Eventually.of_forall (fun t y hy => (mem_filter.mp hy).2)) d₁ d₂
  have hB : (0 : ℝ) < B := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) Z.branch.hyperbolic)
  exact ⟨(2-σ)/B,div_lt_div_of_pos_right (sub_lt_self _ hσ) hB, h.power hB⟩

end BeyondBox.SpecializationFields
