module

public import BeyondBox.QuotientLift.Scales
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.Ideal.Span

/-!
# Bounded multiplicity of integral generators in scaled boxes
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open NumberField Finset

variable (K : Type*) [Field K] [NumberField K]

def principal (x : 𝓞 K) : Ideal (𝓞 K) := Ideal.span {x}

/-- The bound is uniform in the common scale. The proof only uses the
finiteness of algebraic integers in a bounded archimedean region. -/
theorem bounded_associates {c d : ℝ} (hc : 0 < c) :
    ∃ M : ℕ, 0 < M ∧ ∀ (R : ℝ), 0 < R → ∀ S : Finset (𝓞 K),
      (∀ x ∈ S, ∀ φ : K →+* ℂ, c * R ≤ ‖φ x‖ ∧ ‖φ x‖ ≤ d * R) →
      S.card ≤ (S.image (principal K)).card * M := by
  let U := (Embeddings.finite_of_norm_le K ℂ (d/c)).toFinset
  refine ⟨U.card + 1, Nat.succ_pos _, fun R hR S hS ↦ ?_⟩
  let T := S.image (principal K)
  let r (J : Ideal (𝓞 K)) := if h : J ∈ T then (mem_image.mp h).choose else 0
  have hr (J : Ideal (𝓞 K)) (h : J ∈ T) : r J ∈ S ∧ principal K (r J) = J := by
    unfold r
    rw [dite_eq_left h]
    exact (mem_image.mp h).choose_spec
  let F (J : Ideal (𝓞 K)) := U.image fun z ↦ (r J : K) * z
  have hs : S.image (fun x : 𝓞 K ↦ (x : K)) ⊆ T.biUnion F := by
    intro y hy'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    let J := principal K x
    have hj : J ∈ T := mem_image_of_mem _ hx
    obtain ⟨hy,he⟩ := hr J hj
    have hd : r J ∣ x := by
      rw [← Ideal.mem_span_singleton]
      change x ∈ principal K (r J)
      rw [he]
      exact Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨z,hz⟩ := hd
    have hz' : (x : K) = (r J : K) * z := by rw [hz]; rfl
    refine mem_biUnion.mpr ⟨J,hj,mem_image.mpr ⟨z, ?_, hz'.symm⟩⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨SetLike.coe_mem z, fun φ ↦ ?_⟩
    apply (le_div_iff₀ hc).mpr
    apply le_of_mul_le_mul_right _ hR
    rw [mul_assoc]
    calc
      _ ≤ ‖φ (z : K)‖ * ‖φ (r J : K)‖ := by
        exact mul_le_mul_of_nonneg_left (hS _ hy φ).1 (norm_nonneg _)
      _ = ‖φ (x : K)‖ := by rw [hz', map_mul, norm_mul, mul_comm]
      _ ≤ _ := (hS x hx φ).2
  calc
    S.card = (S.image (fun x : 𝓞 K ↦ (x : K))).card :=
      (card_image_of_injective _ (fun _ _ h ↦ Subtype.ext h)).symm
    _ ≤ (T.biUnion F).card := card_le_card hs
    _ ≤ ∑ J ∈ T, (F J).card := card_biUnion_le
    _ ≤ ∑ _ ∈ T, (U.card+1) := sum_le_sum fun _ _ ↦ card_image_le.trans (by omega)
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- Passing from distinct generators to distinct ideals and changing to
the degree-normalized scale. The admissible ideals form the subtype A. -/
theorem abundance_ideals {k : ℕ} (hk : 0 < k)
    {c l d e f : ℝ} (hc : 0 < c) (hl : 0 < l) (hd : 0 < d) (he : 0 < e)
    (P : Ideal (𝓞 K) → Prop) (N : Ideal (𝓞 K) → ℕ)
    (h : ∀ᶠ H : ℝ in Filter.atTop, ∃ S : Finset (𝓞 K),
      c * H ^ (5*k) ≤ (S.card : ℝ) ∧ ∀ x ∈ S,
        (∀ φ : K →+* ℂ, e * H ^ 9 ≤ ‖φ x‖ ∧ ‖φ x‖ ≤ f * H ^ 9) ∧
        l * H ^ (9*k) ≤ (N (principal K x) : ℝ) ∧ (N (principal K x) : ℝ) ≤ d * H ^ (9*k) ∧
        P (principal K x)) : Abundance (fun J : {I // P I} ↦ N J) := by
  obtain ⟨M,hM,hb⟩ := bounded_associates K (d := f) he
  apply abundance_of_degree _ hk (show 0 < c / M by positivity) hl hd
  filter_upwards [h, Filter.eventually_gt_atTop 0] with H hs hH
  obtain ⟨S,hS,hx⟩ := hs
  let T := S.image (principal K)
  have ht : ∀ J ∈ T, l * H ^ (9*k) ≤ (N J : ℝ) ∧ (N J : ℝ) ≤ d * H ^ (9*k) ∧ P J := by
    intro J hj
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hj
    exact (hx x hx').2
  let ι : T ↪ {J // P J} :=
    ⟨fun J ↦ ⟨J.val,(ht J.val J.property).2.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun j : {J // P J} ↦ j.val) h)⟩
  refine ⟨T.attach.map ι, ?_, ?_⟩
  · rw [card_map, card_attach, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    apply hS.trans
    exact_mod_cast hb (H ^ 9) (by positivity) S (fun x h ↦ (hx x h).1)
  · intro J hJ
    obtain ⟨j,_,rfl⟩ := mem_map.mp hJ
    exact ⟨(ht j j.property).1,(ht j j.property).2.1⟩
end BeyondBox.QuotientLift
