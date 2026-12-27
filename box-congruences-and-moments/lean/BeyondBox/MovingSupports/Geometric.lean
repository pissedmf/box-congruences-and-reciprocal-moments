module

public import BeyondBox.MovingSupports.Selection

/-!
# Escape from geometrically proper cuts, including those containing the rational trace
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.MovingSupports

namespace SupportSystem

variable {P Y : Type} (S : SupportSystem P Y)

def Cover (y : Y) (K : ℕ) (V : Set P) : Prop :=
  ∃ s : Finset Y, s.card ≤ K ∧
    (∀ z ∈ s, S.degree z ≤ K ∧ S.dim z < S.dim y) ∧
    ∀ x ∈ S.points y, x ∈ V → ∃ z ∈ s, x ∈ S.points z

/-- A geometric cut can be proper even when it contains every rational
point of a support. The lower-dimensional cover suffices to detect it. -/
def GeometricEscape (A : ℕ → Finset P) (y : ℕ → Y) : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ V : Set P, S.Cover (y i) K V →
      (((A i).filter (· ∈ V)).card : ℝ) < ε * (A i).card

variable {S} {E A : ℕ → Finset P} {y : ℕ → Y}

theorem GeometricEscape.escapes (he : S.GeometricEscape A y) (hd : S.Decomposition)
    {B : ℕ} (hy : ∀ i, S.degree (y i) ≤ B) : S.Escapes A y := by
  intro D ε hε
  obtain ⟨K,hK⟩ := hd B D
  filter_upwards [he K ε hε] with i hi V hv hp
  exact hi V (hK _ (hy i) V hv hp)

theorem GeometricEscape.subsequence (he : S.GeometricEscape A y)
    {u : ℕ → ℕ} (hu : StrictMono u) : S.GeometricEscape (A ∘ u) (y ∘ u) :=
  fun K ε hε ↦ hu.tendsto_atTop.eventually (he K ε hε)

theorem GeometricEscape.retain (he : S.GeometricEscape A y)
    (hs : ∀ᶠ i in atTop, E i ⊆ A i ∧ (A i).card ≤ 2 * (E i).card) :
    S.GeometricEscape E y := by
  intro K ε hε
  filter_upwards [he K (ε / 2) (by positivity), hs] with i hi hi' V hv
  have h : ((A i).card : ℝ) ≤ 2 * (E i).card := by exact_mod_cast hi'.2
  calc
    _ ≤ (((A i).filter (· ∈ V)).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hi'.1))
    _ < ε / 2 * (A i).card := hi _ hv
    _ ≤ _ := by nlinarith

theorem selectGeometric
    (hg : Tendsto (fun i ↦ ((E i).card : ℝ)) atTop atTop) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ (y : ℕ → Y) (A : ℕ → Finset P)
      (r B : ℕ) (c : ℝ), 0 < r ∧ 0 < c ∧
      (∀ i, S.dim (y i) = r ∧ S.degree (y i) ≤ B ∧
        A i = S.trace (E (u i)) (y i) ∧ c * (E (u i)).card ≤ (A i).card) ∧
      S.GeometricEscape A y := by
  have hex := S.exists_concentrated E
  let r := Nat.find hex
  have h : S.Concentrated E r := Nat.find_spec hex
  have hr := h.pos hg
  obtain ⟨B,c,hc,h⟩ := h
  obtain ⟨u,hu,hu'⟩ := extraction_of_frequently_atTop h
  choose y hy using hu'
  refine ⟨u,hu,y,fun i ↦ S.trace (E (u i)) (y i),r,B,c,hr,hc,
    fun i ↦ ⟨(hy i).1,(hy i).2.1,rfl,(hy i).2.2⟩,?_⟩
  intro K ε hε
  let δ : ℝ := ε * c / (K+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : (K : ℝ) * δ < ε * c := by
    calc
      _ < ((K : ℝ) + 1) * δ := by linarith
      _ = _ := by unfold δ; field_simp
  have hmin : ∀ k < r, ¬ S.Concentrated E k := fun _ hk ↦ Nat.find_min hex hk
  filter_upwards [hu.tendsto_atTop.eventually (minimal_small hmin K hδ),
    hu.tendsto_atTop.eventually (hg.eventually_gt_atTop 0)] with i hi hpos V hv
  obtain ⟨s,hs,hs',hs''⟩ := hv
  have hsub : ((S.trace (E (u i)) (y i)).filter (· ∈ V)) ⊆
      s.biUnion (S.trace (E (u i))) := by
    intro x hx
    obtain ⟨ha,hv'⟩ := mem_filter.mp hx
    obtain ⟨he,hy'⟩ := S.mem_trace.mp ha
    obtain ⟨z,hz,hz'⟩ := hs'' x hy' hv'
    exact mem_biUnion.mpr ⟨z,hz,S.mem_trace.mpr ⟨he,hz'⟩⟩
  calc
    _ ≤ (∑ z ∈ s, ((S.trace (E (u i)) z).card : ℝ)) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _z ∈ s, δ * (E (u i)).card := sum_le_sum fun z hz ↦
      (hi z ((hs' z hz).2.trans_eq (hy i).1) (hs' z hz).1).le
    _ = (s.card : ℝ) * δ * (E (u i)).card := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (K : ℝ) * δ * (E (u i)).card := by gcongr
    _ < ε * c * (E (u i)).card := mul_lt_mul_of_pos_right hδ' hpos
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hy i).2.2 hε.le

end SupportSystem
end BeyondBox.MovingSupports
