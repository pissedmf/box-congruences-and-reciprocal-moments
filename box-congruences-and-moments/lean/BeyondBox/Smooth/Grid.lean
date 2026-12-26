module

public import BeyondBox.Grid.Dimension
public import BeyondBox.Smooth.Exceptional

/-!
# The exceptional grid estimate in dimension h+1

This finite form of the smoothness test includes the geometric
exceptional set, with an explicit counting constant in terms of
the uniform projection degree. It uses no height input.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Smooth

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {h : ℕ}
universe v

theorem grid (d : σ → ℕ) (k : ℕ) (h : ℕ) :
    ∃ b : ℕ, ∀ (L : Type v) [Field L] [IsAlgClosed L],
      (∀ m : ℕ, 0 < m → m ≤ b → (m : L) ≠ 0) →
      ∀ G : σ → MvPolynomial (σ ⊕ Fin (h+1)) L, SmoothData G d →
      ∀ (N : ℕ), 1 ≤ N →
      ∀ E : Finset ((σ ⊕ Fin (h+1)) → L),
      (∀ i, (E.image fun x => x i).card ≤ N) → (∀ x ∈ E, Moving G k x) →
        E.card ≤ (b+1)^(Fintype.card σ + (h+1)) * N^h := by
  choose c hc using fun π : Fin (h+1) → σ ⊕ Fin (h+1) => exceptional.{v} d π k
  let b := univ.sup c
  refine ⟨b,fun L _ _ hL G hG N hn E hw he => ?_⟩
  let e := (Fintype.equivFin (σ ⊕ Fin (h+1))).symm
  let u : ((σ ⊕ Fin (h+1)) → L) → (Fin _ → L) := fun x => x ∘ e
  have hu : Function.Injective u := by
    intro x y hxy
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun hxy j
  have ht : Grid.Width (E.image u) N := by
    intro i
    rw [image_image]
    exact hw (e i)
  have hr : Grid.Relations (E.image u) (h+1) b := by
    intro π
    have hb : c (e ∘ π) ≤ b := le_sup (f := c) (mem_univ _)
    obtain ⟨P,hP,hd,hx⟩ := hc (e ∘ π) L (fun m hm h' => hL m hm (h'.trans hb)) G hG
    refine ⟨P,hP,hd.trans hb,fun y hy => ?_⟩
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hy
    exact hx x (he x hx')
  have h' := Grid.dimension ht hr hn
  rwa [card_image_of_injective _ hu,Fintype.card_sum,Fintype.card_fin] at h'

end BeyondBox.Smooth
