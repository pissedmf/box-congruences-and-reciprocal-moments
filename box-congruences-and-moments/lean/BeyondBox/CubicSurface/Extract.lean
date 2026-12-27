module

public import BeyondBox.CubicSurface.Standard
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Two mixed projections separate one-dimensional fibres from finite fibres
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicSurface

open MvPolynomial

variable {k K : Type} [Field k] [Field K] {m n l : ℕ} {C : Chart k n} {ι : k →+* K}

theorem Chart.products (h : C.irreducible ι) (i : Fin m → Fin 2) (j : Fin l → Fin (n+2)) :
    NoProduct ι (C.locus ι) (fun x => C.target ι x ∘ i) (fun x => x ∘ j) := by
  let φ : Poly k m →+* MvPolynomial (Fin 2 ⊕ Fin (n+2)) k :=
    (rename (Sum.inl ∘ i)).toRingHom
  let w : Fin l → MvPolynomial (Fin 2 ⊕ Fin (n+2)) k := X ∘ Sum.inr ∘ j
  have hφ (x : Base n K) :
      (eval₂Hom ι (C.graph ι x)).comp φ = eval₂Hom ι (C.target ι x ∘ i) := by
    apply RingHom.ext
    intro g
    change eval₂Hom ι _ (rename (Sum.inl ∘ i) g) = _
    rw [eval₂Hom_rename]
    rfl
  intro g Q hq
  have hg (x) : eval₂Hom ι (C.graph ι x) (φ g) = eval₂Hom ι (C.target ι x ∘ i) g :=
    DFunLike.congr_fun (hφ x) g
  have hQ (x) :
      eval₂Hom ι (C.graph ι x) (eval₂Hom φ w Q) = value ι (C.target ι x ∘ i) (x ∘ j) Q := by
    rw [map_eval₂Hom,hφ]
    simp only [w,Function.comp_apply,eval₂Hom_X']
    rfl
  specialize h (φ g) (eval₂Hom φ w Q)
  simp_rw [hg,hQ] at h
  exact h hq

theorem dominant_first (h : Dominant ι (C.locus ι) (fun x => C.target ι x)) :
    Dominant ι (C.locus ι) (fun x => C.target ι x ∘ (fun _ : Fin 1 => 0)) := by
  intro g hg
  let i : Fin 1 → Fin 2 := fun _ => 0
  apply rename_injective i (Function.injective_of_subsingleton _)
  rw [map_zero]
  apply h
  intro x hx
  rw [eval₂Hom_rename]
  exact hg x hx

/-- Relations for the base-field points of each fibre. -/
def EquationOn (C : Chart k n) (ι : k →+* K) (B : ℕ) (y : Fin 2 → k)
    (j : Fin l → Fin (n+2)) : Prop :=
  ∃ P : Poly k l, P ≠ 0 ∧ P.totalDegree ≤ B ∧
    ∀ z : Fin (n+2) → k, (ι ∘ z) ∈ C.locus ι →
      C.target ι (ι ∘ z) = ι ∘ y → eval (z ∘ j) P = 0

variable {B : ℕ}

/-- Fixing even the first target coordinate leaves a relation on each
pair of source coordinates. A scalar specialization never kills every
coefficient of a primitive relation. -/
theorem curve (ir : C.irreducible ι)
    (dom : Dominant ι (C.locus ι) (fun x => C.target ι x))
    (pr : C.projected ι B) (y : Fin 2 → k) (j : Fin 2 → Fin (n+2)) :
    EquationOn C ι B y j := by
  let i : Fin 1 → Fin 2 := fun _ => 0
  obtain ⟨P,r,h⟩ := primitive_relation (dominant_first dom) (Chart.products ir i j)
    (pr 1 2 rfl i j)
  exact ⟨_,h.one (y ∘ i),(specialized_degree P _).trans r.outer,
    fun z hz he => specialized_zero r hz (by rw [he]; rfl) rfl⟩

/-- With both target coordinates fixed, each source coordinate
satisfies a univariate equation outside at most B² exceptional values. -/
theorem finite_coordinate [Fintype k] (bez : PlaneBezout) (ir : C.irreducible ι)
    (dom : Dominant ι (C.locus ι) (fun x => C.target ι x))
    (pr : C.projected ι B) (j : Fin 1 → Fin (n+2)) :
    ∃ E : Finset (Fin 2 → k), E.card ≤ B ^ 2 ∧ ∀ y ∉ E, EquationOn C ι B y j := by
  obtain ⟨P,r,h⟩ := primitive_relation dom (Chart.products ir id j) (pr 2 1 rfl id j)
  refine ⟨bad P,bad_card bez r h,?_⟩
  intro y hy
  refine ⟨_,fun he => hy (mem_filter.mpr ⟨mem_univ _,he⟩),
    (specialized_degree P y).trans r.outer,?_⟩
  exact fun z hz he => specialized_zero r hz he rfl

theorem finite_fibres [Fintype k] (bez : PlaneBezout) (ir : C.irreducible ι)
    (dom : Dominant ι (C.locus ι) (fun x => C.target ι x))
    (pr : C.projected ι B) :
    ∃ E : Finset (Fin 2 → k), E.card ≤ (n+2) * B ^ 2 ∧
      ∀ y ∉ E, ∀ j : Fin 1 → Fin (n+2), EquationOn C ι B y j := by
  choose E hs h using fun i : Fin (n+2) => finite_coordinate bez ir dom pr (fun _ => i)
  refine ⟨univ.biUnion E,card_biUnion_le.trans ?_,?_⟩
  · simpa using (sum_le_sum fun i (_ : i ∈ univ) => hs i)
  · intro y hy j
    have hm : y ∉ E (j 0) := fun he => hy (mem_biUnion.mpr ⟨_,mem_univ _,he⟩)
    rw [show j = fun _ => j 0 by funext t; rw [Subsingleton.elim t 0]]
    exact h (j 0) y hm

end BeyondBox.CubicSurface
