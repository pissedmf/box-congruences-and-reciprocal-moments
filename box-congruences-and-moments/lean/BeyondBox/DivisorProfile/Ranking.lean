module

public import BeyondBox.DivisorProfile.Sticks
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Data.Set.Card

/-!
# A measurable decreasing rearrangement of the stick process
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Topology
open scoped Classical

namespace BeyondBox.DivisorProfile

abbrev IndexSets (k : ℕ) := {s : Finset ℕ // s.card = k+1}

/-- The coordinate of rank k is the maximum of the minima over k+1 indices.
This formula defines a measurable function also off the almost sure event. -/
def ordered (V : ℕ → ℝ) (k : ℕ) : ℝ :=
  ⨆ s : IndexSets k, ⨅ i : ↥s.val, V i

@[fun_prop] theorem measurable_ordered : Measurable ordered := by
  apply Measurable.of_eval
  intro k
  exact Measurable.iSup fun s : IndexSets k =>
    Measurable.iInf fun i : ↥s.val => measurable_pi_apply (i:ℕ)

theorem ordered_eq {V : ℕ → ℝ} {e : ℕ ≃ ℕ} (h : Antitone (V ∘ e)) :
    ordered V = V ∘ e := by
  funext k
  let A (s : IndexSets k) := ⨅ i : ↥s.val, V i
  let t : IndexSets k := ⟨(range (k+1)).image e, by
    rw [card_image_of_injective _ e.injective, card_range]⟩
  have hne : Nonempty (IndexSets k) := ⟨t⟩
  have hu (s : IndexSets k) : A s ≤ V (e k) := by
    by_contra! hlt
    have hsub : s.val ⊆ (range k).image e := by
      intro a ha
      obtain ⟨i,rfl⟩ := e.surjective a
      have hb : BddBelow (Set.range (fun j : ↥s.val => V j)) := (Set.finite_range _).bddBelow
      have hi : i < k := by
        by_contra! hki
        have h₁ : A s ≤ V (e i) := ciInf_le hb ⟨e i, ha⟩
        exact hlt.not_ge (h₁.trans (h hki))
      exact mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
    have hc := (card_le_card hsub).trans card_image_le
    rw [s.property,card_range] at hc
    omega
  have hb : BddAbove (Set.range A) := by
    refine ⟨V (e k), ?_⟩
    rintro _ ⟨s,rfl⟩
    exact hu s
  change (⨆ s, A s) = V (e k)
  refine le_antisymm (ciSup_le hu) (le_trans ?_ (le_ciSup hb t))
  have hn : Nonempty ↥t.val :=
    ⟨⟨e k,mem_image.mpr ⟨k,mem_range.mpr (lt_add_one _),rfl⟩⟩⟩
  apply le_ciInf
  rintro ⟨i,hi⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact h (Nat.le_of_lt_succ (mem_range.mp hj))

def preceding (V : ℕ → ℝ) (i : ℕ) := {j | V i < V j}

theorem ordered_exists {V : ℕ → ℝ} (hp : ∀ i, 0 < V i) (hs : Summable V)
    (hi : Function.Injective V) : ∃ e : ℕ ≃ ℕ, StrictAnti (V ∘ e) := by
  have hf (i : ℕ) : (preceding V i).Finite := by
    have h := eventually_cofinite.mp (hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (hp i)))
    exact h.subset fun _ hj => not_lt_of_ge (le_of_lt hj)
  let R (i : ℕ) := (preceding V i).ncard
  have hlt {i j : ℕ} (hij : V i < V j) : R j < R i := by
    apply Set.ncard_lt_ncard _ (hf i)
    exact ⟨fun _ h => hij.trans h, fun h => (lt_irrefl (V j)) (h (show j ∈ preceding V i from hij))⟩
  have hr : Function.Injective R := by
    intro i j hij
    rcases lt_trichotomy (V i) (V j) with h|h|h
    · exact ((hlt h).ne hij.symm).elim
    · exact hi h
    · exact ((hlt h).ne hij).elim
  let E := Equiv.ofInjective R hr
  have hInf : Infinite (Set.range R) := Infinite.of_injective E E.injective
  let F := Nat.Subtype.orderIsoOfNat (Set.range R)
  let e := F.toEquiv.trans E.symm
  have he (i : ℕ) : R (e i) = (F i).val := congrArg Subtype.val (E.apply_symm_apply (F i))
  refine ⟨e, ?_⟩
  intro i j hij
  have hij' : R (e i) < R (e j) := by
    rw [he,he]
    exact F.strictMono hij
  change V (e j) < V (e i)
  rcases lt_trichotomy (V (e j)) (V (e i)) with h|h|h
  · exact h
  · exact (hij.ne (e.injective (hi h.symm))).elim
  · exact (hij'.not_ge (hlt h).le).elim

def pdProcess (U : ℕ → ℝ) := ordered (stick U)

@[fun_prop] theorem measurable_pdProcess : Measurable pdProcess :=
  measurable_ordered.comp measurable_stick

def poissonDirichlet : Measure (ℕ → ℝ) := (iid unitUniform).map pdProcess

instance poissonDirichlet_prob : IsProbabilityMeasure poissonDirichlet :=
  (Measure.isProbabilityMeasure_map_iff measurable_pdProcess.aemeasurable).mpr inferInstance

theorem pdProcess_order :
    ∀ᵐ U ∂iid unitUniform, StrictAnti (pdProcess U) ∧ ∃ e : ℕ ≃ ℕ, pdProcess U = stick U ∘ e := by
  filter_upwards [unit_coordinates, stick_injective] with U hu hi
  have h := stick_bounds hu
  obtain ⟨e,he⟩ := ordered_exists h.1 h.2.1 hi
  have he' : pdProcess U = stick U ∘ e := ordered_eq he.antitone
  exact ⟨he'.symm ▸ he, e, he'⟩

theorem pdProcess_ranked : RankedPD (iid unitUniform) pdProcess :=
  ⟨id, MeasurePreserving.id _, pdProcess_order.mono (fun _ h => h.2)⟩

end BeyondBox.DivisorProfile
