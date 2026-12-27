module

public import BeyondBox.CubicSurface.Primitive

/-!
# Specialization in one variable and the finite exceptional set in two
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicSurface

open MvPolynomial

variable {k : Type*} [Field k] {n B : ℕ}

/-- The ordinary plane Bézout inequality for a simultaneous zero set
without a common curve. The defining family can have any finite size. -/
def PlaneBezout : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (C : Finset (Poly F 2)),
    (∀ P ∈ C, P.totalDegree ≤ d) →
    (∀ g, (∀ P ∈ C, g ∣ P) → g.totalDegree = 0) →
    ∀ T : Finset (Fin 2 → F), (∀ u ∈ T, ∀ P ∈ C, eval u P = 0) → T.card ≤ d ^ 2

private theorem factor (u : Fin 1 → k) (P : Poly k 1) :
    (X 0 - C (u 0)) ∣ P - C (eval u P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i h =>
    have hi : i = 0 := Subsingleton.elim ..
    rw [hi,map_mul,eval_X,map_mul]
    have he : p * X 0 - C (eval u p) * C (u 0) =
        (p - C (eval u p)) * X 0 + C (eval u p) * (X 0 - C (u 0)) := by ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_left _ _)

theorem Primitive.one {P : Mixed k 1 n} (h : Primitive P) (u : Fin 1 → k) :
    P.map (eval u) ≠ 0 := by
  intro he
  have hd : (X (0 : Fin 1) - C (u 0)).totalDegree = 0 := by
    apply h
    intro i
    have h₀ : eval u (P.coeff i) = 0 := by rw [← coeff_map,he]; simp
    simpa only [h₀,map_zero,sub_zero] using factor u (P.coeff i)
  have hc := totalDegree_eq_zero_iff_eq_C.mp hd
  have h₁ := congrArg (eval u) hc
  have h₂ := congrArg (eval (fun _ => u 0 + 1)) hc
  simp only [map_sub,eval_X,eval_C,sub_self,add_sub_cancel_left] at h₁ h₂
  exact one_ne_zero (h₂.trans h₁.symm)

variable {K A : Type*} [Field K] {ι : k →+* K} {S : Set A}
    {t : A → Fin 2 → K} {z : A → Fin n → K}

def bad [Fintype k] (P : Mixed k 2 n) : Finset (Fin 2 → k) :=
  univ.filter fun u => P.map (eval u) = 0

theorem bad_card {k : Type} [Field k] [Fintype k] {ι : k →+* K} {P : Mixed k 2 n}
    (bez : PlaneBezout) (r : Relation ι S t z B B P) (h : Primitive P) :
    (bad P).card ≤ B ^ 2 := by
  let C := P.support.image P.coeff
  refine bez k B C ?_ ?_ _ ?_
  · intro f hf
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    exact r.inner j
  · intro g hg
    apply h
    intro j
    by_cases e : P.coeff j = 0
    · rw [e]
      exact dvd_zero _
    exact hg _ (mem_image_of_mem _ (mem_support_iff.mpr e))
  · intro u hu f hf
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    rw [← coeff_map,(mem_filter.mp hu).2]
    simp

end BeyondBox.CubicSurface
