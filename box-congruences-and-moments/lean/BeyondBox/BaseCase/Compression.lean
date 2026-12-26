module

public import BeyondBox.BaseCase.Presentation

/-!
# Uniform inclusion of the original systems in the square chart

For a fixed prime and cutoff the same parameter vector works for all
points and all measurements. No equivalence of the two families has
to be assumed.
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments BeyondBox.Sparse BeyondBox.Height
open scoped Classical

namespace BeyondBox.BaseCase

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (W j)]
  {Λ : Finset (J → ℕ)} {θ : J → ℝ} {F : Family W} {K N d r : ℕ} {α δ σ C : ℝ}
  {p : ℕ} [Fact p.Prime]

namespace Layout

variable (L : Layout ι W Λ)

open Specialization MvPolynomial Systems

omit [Fintype J] [∀ j, Fintype (W j)] in
theorem lift_test (c : Entries L.Γ → ℤ) (s : ι → ℤ) :
    Cluster.params (fun e => (c e : ZMod p)) (fun i => (s i : ZMod p)) =
    (Int.castRingHom (ZMod p)).comp (Witness.specialize c s) := by
  apply ringHom_ext
  · intro z
    simp [Cluster.params,Witness.specialize]
  intro j
  simp [Cluster.params,Witness.specialize]
  cases j <;> rfl

omit [Fintype J] [∀ j, Fintype (W j)] in
theorem compress (h : L.Presents F) {R : ℕ → Values W p → Prop}
    (hR : F p R) (K : ℕ) :
    ∃ a : L.chart.Param → ZMod p, ∀ s, R K s → L.chart.Pass a K s := by
  obtain ⟨G,hG⟩ := h p R hR
  obtain ⟨v,hv⟩ := Systems.compress L.Γ G K
  let c (j) := ((v j).val:ℤ)
  have h₀ (j) : (c j : ZMod p) = v j := cast_lift _
  refine ⟨L.encode v,fun s hs => ?_⟩
  obtain ⟨x,hx,hx'⟩ := hG _ _ hs
  obtain ⟨h₁,h₂⟩ := hv c h₀ _ hx'
  rw [L.pass,L.encode_decode,← funext hx,← funext h₀]
  constructor
  · intro j
    exact h₁ j
  obtain ⟨B,hB,hu⟩ := Witness.unit h₂ (dvd_refl p)
  refine ⟨B,hB,?_⟩
  rw [L.lift_test]
  change ((Witness.specialize c x B:ℤ) : ZMod p) ≠ 0
  rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]

end Layout

end BeyondBox.BaseCase
