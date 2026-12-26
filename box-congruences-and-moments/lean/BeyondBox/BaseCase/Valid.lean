module

public import BeyondBox.BaseCase.Parameters

/-!
# Every accepted solution supplies both divisibility and a unit path test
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

omit [DecidableEq ι] in
theorem change_origin {Γ : Finset (ι → ℕ)} {c : Systems.Entries Γ → ℤ} {x y : ι → ℤ}
    (h : Systems.Rigid Γ p K c x) (he : ∀ i, (y i : ZMod p) = x i) :
    Systems.Rigid Γ p K c y := by
  intro q hq hd u hu hz
  have eq := (Nat.prime_dvd_prime_iff_eq hq.out (Fact.out : p.Prime)).mp hd
  subst q
  apply h _ hd u hu
  intro i
  rw [hz]
  simpa only [map_intCast] using congrArg (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) (he i)

omit [Fintype J] [∀ j, Fintype (W j)] in
theorem valid (h : L.Presents F) (a : Maps D W p) (s : Values W p)
    {R : ℕ → Values W p → Prop} (hR : F p R) (K : ℕ) :
    ∃ c : Systems.Entries L.Γ → ZMod p, ∀ q : L.Slots D → ℤ,
      (∀ j, (q j : ZMod p) = L.record a s c j) →
      ∀ x, R K (observe a s x) → L.Valid K p q x := by
  obtain ⟨G,hG⟩ := h p R hR
  obtain ⟨c,hc⟩ := Systems.compress L.Γ G K
  refine ⟨c,fun q hq x hx => ?_⟩
  obtain ⟨y,hy,hGood⟩ := hG _ _ hx
  obtain ⟨h₁,h₂⟩ := hc (L.coeff q) (fun e => hq (.inr (.inr e))) y hGood
  have he (i) : (L.matrix q x i : ZMod p) = y i :=
    (L.lifted a s hq x i).trans (hy i).symm
  refine ⟨fun j => ?_,Witness.unit (change_origin h₂ he) (dvd_refl p)⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom (ZMod p) (Systems.evaluate _ _ _ _) = 0
  rw [Systems.evaluate_map,show Int.castRingHom (ZMod p) ∘ L.matrix q x =
      (fun i => (y i:ZMod p)) from funext he]
  exact h₁ j

end Layout

end BeyondBox.BaseCase
