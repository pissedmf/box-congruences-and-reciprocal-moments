module

public import BeyondBox.SpecializationFields.Rates
public import BeyondBox.SpecializationFields.Direct
public import BeyondBox.SpecializationFields.Uniform

/-!
# The primary field-count theorem on complete discriminant fibres
-/

@[expose] public section

noncomputable section

open Finset Filter Real BoxMoments.Geometry BeyondBox.BranchFactors
open scoped Classical

namespace BeyondBox.SpecializationFields

variable {τ κ : Type*} {f : τ → κ} {d : κ → ℕ} {B : ℕ}

/-- All connected parameters, indexed by the height scale T. -/
structure Counted (f : τ → κ) (d : κ → ℕ) (B : ℕ) where
  connected : κ → Prop
  params : ℝ → Finset τ
  mem : ∀ T : ℝ, 1 ≤ T → ∀ t, t ∈ params T ↔ connected (f t) ∧ (d (f t) : ℝ) ≤ T ^ B

namespace Counted

variable (N : Counted f d B)

def points (X : ℝ) := N.params (X ^ (1 / (B : ℝ)))

def fields (X : ℝ) := (N.points X).image f

theorem complete : ∀ᶠ T : ℝ in atTop, Complete (N.params T) f := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  intro x hx
  obtain ⟨y,hy,he⟩ := mem_image.mp hx
  rw [N.mem T hT, ← he]
  exact (N.mem T hT y).mp hy

theorem mem_points (hb : 0 < B) {X : ℝ} (hx : 1 ≤ X) (x : τ) :
    x ∈ N.points X ↔ N.connected (f x) ∧ (d (f x) : ℝ) ≤ X := by
  have hB : (0 : ℝ) < B := Nat.cast_pos.mpr hb
  rw [points, N.mem _ (one_le_rpow hx (by positivity)), ← rpow_mul_natCast
    (zero_le_one.trans hx), one_div, inv_mul_cancel₀ hB.ne',rpow_one]

theorem mem_fields (hb : 0 < B) {X : ℝ} (hx : 1 ≤ X) (k : κ) :
    k ∈ N.fields X ↔ N.connected k ∧ (d k : ℝ) ≤ X ∧ ∃ t, f t = k := by
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    obtain ⟨hc,hd⟩ := (N.mem_points hb hx t).mp ht
    exact ⟨hc,hd,t,rfl⟩
  · rintro ⟨hc,hd,t,rfl⟩
    exact mem_image_of_mem f ((N.mem_points hb hx t).mpr ⟨hc,hd⟩)

end Counted

variable {Γ ι K : Type*} [Group Γ] [Fintype Γ] [MulAction Γ τ] [Fintype ι]
    [Field K] [CharZero K] {m : ℕ} {b : BranchData ι m B} {bad : Finset ℕ}
    {A : Reduced τ} {F : SplitForm K A.r} {A₀ : PrimitiveChart F A.h A.F}
    {V I : ℝ} {pairs : Datum → Prop}

/-- The two estimates supplied by the parameter count, stated before
dividing by the group of base transformations. -/
structure ParameterEstimates (N : Counted f d B) (A : Reduced τ)
    (S : ℝ → Finset τ) (V I σ : ℝ) : Prop where
  retained : Retained A S
  subset : ∀ᶠ T in atTop, S T ⊆ N.params T
  main : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
    |((N.params T).card : ℝ) - V / 2 * I * T ^ 2| ≤ C * T ^ (2 - σ)
  discard : Upper (fun T => (N.params T \ S T).card) (2 - σ)

variable {S : ℝ → Finset τ} {N : Counted f d B}

theorem ParameterEstimates.expansion {σ : ℝ} (E : ParameterEstimates N A S V I σ) :
    Expansion (fun T => (N.params T).card) (V / 2 * I) 2 (2 - σ) := by
  unfold Expansion Upper
  simpa only [rpow_two] using E.main

omit [Fintype Γ] in
theorem symmetry_pair_bound (Q : Contacts A (d ∘ f) bad b)
    (hbad : 0 < supportProduct bad) (hb : HeathBrown F F)
    (E : IsomSchemes A₀ A₀ f f (sameOrbit Γ)) (hs : Retained A S) :
    Upper (fun t => (offPairs (S t) (S t) f f (sameOrbit Γ)).card) (2 - saving m B) := by
  have hr : 3 ≤ A.r := Q.degree.symm ▸ b.three_le
  exact scaled_pairs hr hb E hbad (ram := fun k => ramified bad (d k))
    Q.supported Q.supported hs hs (saving_le m B)

/-- Primary asymptotic, independent of the stronger uniform-multiplicity result. -/
theorem field_count (Q : Contacts A (d ∘ f) bad b) (hbad : 0 < supportProduct bad)
    (hb : HeathBrown F F) (E : IsomSchemes A₀ A₀ f f (sameOrbit Γ))
    (symm : Symmetry Γ f) (p : ParameterEstimates N A S V I (saving m B)) :
    Expansion (fun X => (N.fields X).card)
      (V / (2 * (Fintype.card Γ : ℝ)) * I) (2 / B) ((2 - saving m B) / B) := by
  have hB : (0 : ℝ) < B := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) b.hyperbolic)
  have he : 0 ≤ 2 - saving m B := by linarith [saving_le m B]
  exact (field_count_direct symm he (N.complete.and p.subset) p.expansion p.discard
    (symmetry_pair_bound Q hbad hb E p.retained)).power hB

/-- All ordered pairs, all exceptional fields and every fixed positive moment
at the same exponent. The product model uses the unblown product boundary. -/
theorem fields_and_moments (Q : Contacts A (d ∘ f) bad b) (hbad : 0 < supportProduct bad)
    (hb : HeathBrown F F) (E : IsomSchemes A₀ A₀ f f (sameOrbit Γ))
    (symm : Symmetry Γ f) (p : ParameterEstimates N A S V I (saving m B))
    (hv : Truncated pairs) (models : ∀ s, PowerModel pairs A bad s) :
    Conclusions Γ N.points f V I (2 / B) ((2 - saving m B) / B) := by
  obtain ⟨U,hu⟩ := uniform_fibres f d Q hv models
  have hB : (0 : ℝ) < B := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) b.hyperbolic)
  have he : 0 ≤ 2 - saving m B := by linarith [saving_le m B]
  exact (from_parameters hu symm he N.complete p.expansion p.discard
    (symmetry_pair_bound Q hbad hb E p.retained)).power hB

theorem leading_positive (Γ : Type*) [Group Γ] [Fintype Γ] (hv : 0 < V) (hi : 0 < I) :
    0 < V / (2 * (Fintype.card Γ : ℝ)) * I := by
  have hk : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.mpr Fintype.card_pos
  positivity

end BeyondBox.SpecializationFields
