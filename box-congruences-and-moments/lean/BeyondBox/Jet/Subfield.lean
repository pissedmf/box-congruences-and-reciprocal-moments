module

public import BeyondBox.Jet.Wronskian

/-!
# Choosing the constant coefficients inside a smaller differential field
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Classical

namespace BeyondBox.Jet

variable {F : Type*} [Field F] {m n : ℕ} {D B : Derivation ℤ F F}

theorem backward {K : Type*} [Field K] (φ : K →+* F)
    (d : Derivation ℤ K K) (he : ∀ x, φ (d x) = D (φ x))
    (f : Fin n → K) (h : wronskian D (φ ∘ f) = 0) :
    ∃ a : Fin n → K, a ≠ 0 ∧ (∀ j, d (a j) = 0) ∧ ∑ j, f j * a j = 0 := by
  apply dependent
  apply φ.injective
  rw [map_zero,← h,wronskian,RingHom.map_det,wronskian]
  congr 1
  have hh (u : K) (k : ℕ) : φ (jet d k u) = jet D k (φ u) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [step,step,he,ih]
  exact Matrix.ext fun i j => hh (f j) i.val

theorem smaller (A : Subfield F) (hd : ∀ x ∈ A, D x ∈ A)
    (f : Fin n → F) (hf : ∀ i, f i ∈ A) (h : wronskian D f = 0) :
    ∃ a : Fin n → F, a ≠ 0 ∧ (∀ j, D (a j) = 0) ∧
      (∑ j, f j * a j) = 0 ∧ ∀ j, a j ∈ A := by
  let l : A →+ A :=
    ⟨⟨fun x => ⟨D x,hd _ x.property⟩,Subtype.ext (map_zero D)⟩,
      fun x y => Subtype.ext (map_add D (x:F) (y:F))⟩
  let d : Derivation ℤ A A := Derivation.mk' l.toIntLinearMap
    (fun x y => Subtype.ext (D.leibniz (x:F) (y:F)))
  let g : Fin n → A := fun i => ⟨f i,hf i⟩
  obtain ⟨a,ha,hc,he⟩ := backward (D := D) A.subtype d (fun _ => rfl) g h
  refine ⟨A.subtype ∘ a,?_,fun j => congrArg Subtype.val (hc j),?_,fun j => (a j).property⟩
  · intro hz
    exact ha (funext fun j => Subtype.ext (congrFun hz j))
  have hh := congrArg A.subtype he
  rw [map_sum,map_zero] at hh
  exact hh

end BeyondBox.Jet
