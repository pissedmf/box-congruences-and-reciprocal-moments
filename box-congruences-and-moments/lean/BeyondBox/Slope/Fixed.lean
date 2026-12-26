module

public import BeyondBox.Slope.Conjugates

/-!
# Descent of a stable subspace by support induction

No finiteness or topology is required of the set of automorphisms.
-/

@[expose] public section

noncomputable section

open Finset Module
open scoped Classical

namespace BeyondBox.Slope

variable {K I : Type*} [Field K] [Fintype I]

def Defined (G : Set (K ≃+* K)) (U : Space K I) : Prop :=
  U ≤ Submodule.span K {x | x ∈ U ∧ ∀ σ ∈ G, σ ∘ x = x}

def supp (z : I → K) := univ.filter fun i => z i ≠ 0

theorem smaller {x y : I → K} {i : I} (hx : x i ≠ 0) (hy : y i = 0)
    (hz : ∀ j, x j = 0 → y j = 0) : (supp y).card < (supp x).card := by
  have h : supp y ⊆ supp x := fun j hj =>
    mem_filter.mpr ⟨mem_univ _,mt (hz j) (mem_filter.mp hj).2⟩
  exact card_lt_card ((ssubset_iff_of_subset h).mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,fun hi => (mem_filter.mp hi).2 hy⟩)

theorem descent {G : Set (K ≃+* K)} {U : Space K I}
    (h : ∀ σ ∈ G, conjugate σ U ≤ U) : Defined G U := by
  let V := Submodule.span K {x | x ∈ U ∧ ∀ σ ∈ G, σ ∘ x = x}
  intro x hx
  change x ∈ V
  induction hn : (supp x).card using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases he : ∀ i, x i = 0
    · rw [show x = 0 from funext he]
      exact V.zero_mem
    push Not at he
    obtain ⟨i,hi⟩ := he
    let z := (x i)⁻¹ • x
    have hz : z ∈ U := U.smul_mem _ hx
    have hz' : z i = 1 := by simp [z,hi]
    have zero (j) (hj : x j = 0) : z j = 0 := by simp [z,hj]
    apply (V.smul_mem_iff (inv_ne_zero hi)).mp
    change z ∈ V
    by_cases hf : ∀ σ ∈ G, σ ∘ z = z
    · exact Submodule.subset_span (show z ∈ {x | x ∈ U ∧ ∀ σ ∈ G, σ ∘ x = x} from ⟨hz,hf⟩)
    push Not at hf
    obtain ⟨σ,hσ,hs⟩ := hf
    let y := σ ∘ z - z
    have hy : y ∈ U := U.sub_mem (h σ hσ (moved σ U hz)) hz
    have yz (j) (hj : x j = 0) : y j = 0 := by simp [y,zero j hj]
    have hy' : y ∈ V := ih _ (hn ▸ smaller hi (show y i = 0 by simp [y,hz']) yz) hy rfl
    obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := by
      by_contra! hz0
      exact (sub_ne_zero.mpr hs) (funext hz0)
    let c := z j / y j
    have hc : z - c • y ∈ V := by
      refine ih _ ?_ (U.sub_mem hz (U.smul_mem c hy)) rfl
      rw [← hn]
      apply smaller (mt (yz j) hj)
      · simp [c,div_mul_cancel₀ _ hj]
      intro l hl
      simp [zero l hl,yz l hl]
    exact (sub_add_cancel z (c • y)) ▸ V.add_mem hc (V.smul_mem c hy')

end BeyondBox.Slope
