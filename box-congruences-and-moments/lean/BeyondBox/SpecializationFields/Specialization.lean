module

public import BeyondBox.SpecializationFields.Counted
public import BeyondBox.SpecializationFields.Model
public import BeyondBox.FieldParameters.Bridge
public import BeyondBox.FieldParameters.Asymptotic
public import BeyondBox.FieldParameters.Rows

/-!
# From the Vojta, local and congruence inputs to the field count
-/

@[expose] public section

noncomputable section

open Finset Filter Real BoxMoments.Geometry BeyondBox.BranchFactors BeyondBox.FieldParameters
open scoped Classical

namespace BeyondBox.SpecializationFields

variable {τ κ ν X ι : Type*} [Fintype ι] {m B : ℕ} {pairs : Datum → Prop}
    {f : τ → κ} {d : κ → ℕ} {A : Reduced τ}

/-- Compatibility of the specialization labels with the local and lattice
models. The asymptotic and the tail bounds do not enter this record. -/
structure SieveData (Z : Cover A ι m B) (N : Counted f d B) (P : Parameters τ ν)
    (L : Local X) (G : Region (2 * (m : ℝ) / B)) where
  label : ∀ t, d (f t) = Z.disc t
  degree : P.degree = (B : ℝ)
  height : ∀ t, P.H t = A.h t
  disc : ∀ t, P.disc t = (Z.disc t : ℝ)
  excess : ∀ t, (P.K t : ℝ) = A.K t
  bounds : Local.Bounds L P.bad G
  depth : DepthRows L
  refinement : Refinement L
  ordinary : L.Ordinary (2 * (m : ℝ) / B)
  charts : Congruences P L G
  fibres : Fibres P m (N.connected ∘ f)

variable {Z : Cover A ι m B} {N : Counted f d B} {P : Parameters τ ν}
    {L : Local X} {G : Region (2 * (m : ℝ) / B)}

def retainedSet (N : Counted f d B) (A : Reduced τ) (T : ℝ) :=
  (N.params T).filter fun x =>
    A.h x ≤ T ^ ((1 : ℝ) + 1/500) ∧ A.K x ≤ T ^ ((1 : ℝ) / 100)

theorem SieveData.estimates (D : SieveData Z N P L G) (hv : Truncated pairs)
    (M : Models pairs A) :
    0 < G.V / 2 * L.eulerI ∧
      ParameterEstimates N A (retainedSet N A) G.V L.eulerI (saving m B) := by
  obtain ⟨_,h₀,h₁⟩ := cover_parameters Z
  have hk := Cutoff.of_cover Z hv M D.degree D.height D.disc D.excess
  have hp : ∀ᶠ T : ℝ in atTop, N.params T = (P.admissible T).filter (N.connected ∘ f) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    ext x
    rw [N.mem T hT,mem_filter,P.mem_admissible T hT,D.degree,rpow_natCast,
      D.label,D.disc,Function.comp_apply,and_comm]
  obtain ⟨⟨J⟩,hi,_⟩ := Local.positive_limits D.depth D.refinement D.bounds D.ordinary h₀ h₁
  have hpos := mul_pos (half_pos G.Vpos) hi
  have hmain := connected_parameters h₀ h₁ D.bounds J D.charts hk D.fibres hp
  refine ⟨hpos,⟨Eventually.of_forall (fun _ _ hx => (mem_filter.mp hx).2),
    Eventually.of_forall (fun _ => filter_subset _ _),hmain,?_⟩⟩
  apply retained_discard h₀ hk
  · filter_upwards [hp] with T h
    rw [h]
    exact filter_subset _ _
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T ht
    intro t hx hh he
    rw [D.height] at hh
    have he' := (Nat.cast_le (α := ℝ)).mpr he
    rw [D.excess] at he'
    exact mem_filter.mpr ⟨hx,hh,he'.trans (Nat.floor_le (by positivity))⟩

variable {Γ K : Type*} [Group Γ] [Fintype Γ] [MulAction Γ τ]
    [Field K] [CharZero K] {F : SplitForm K A.r} {A₀ : PrimitiveChart F A.h A.F}

theorem distinct_specialization_fields (D : SieveData Z N P L G)
    (hv : Truncated pairs) (M : Models pairs A)
    (hb : HeathBrown F F) (E : IsomSchemes A₀ A₀ f f (sameOrbit Γ))
    (symm : Symmetry Γ f) :
    0 < G.V / (2 * (Fintype.card Γ : ℝ)) * L.eulerI ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
        |((N.fields X).card : ℝ) - G.V / (2 * (Fintype.card Γ : ℝ)) *
          L.eulerI * X ^ (2 / (B : ℝ))| ≤ C * X ^ ((2 - saving m B) / B) := by
  obtain ⟨hp,h⟩ := D.estimates hv M
  have hk : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.mpr Fintype.card_pos
  have Q := contactsOfLabels Z (bad := Z.bad.primeFactors) (fun _ h => h) f d D.label
  refine ⟨?_,field_count Q (radical_pos Z.bad) hb E symm h⟩
  rw [show G.V / (2 * (Fintype.card Γ : ℝ)) * L.eulerI =
    (G.V / 2 * L.eulerI) / Fintype.card Γ by field_simp]
  exact div_pos hp hk

theorem specialization_moments (D : SieveData Z N P L G)
    (hv : Truncated pairs) (M : Models pairs A)
    (hb : HeathBrown F F) (E : IsomSchemes A₀ A₀ f f (sameOrbit Γ))
    (symm : Symmetry Γ f) (models : ∀ s, PowerModel pairs A Z.bad.primeFactors s) :
    Conclusions Γ N.points f G.V L.eulerI (2 / B) ((2 - saving m B) / B) := by
  have Q := contactsOfLabels Z (bad := Z.bad.primeFactors) (fun _ h => h) f d D.label
  exact fields_and_moments Q (radical_pos Z.bad) hb E symm (D.estimates hv M).2 hv models

end BeyondBox.SpecializationFields
