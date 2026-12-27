module

public import BeyondBox.SphereBands.Proper
public import BeyondBox.SphereBands.Arc
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Intersections of dense principal opens on the equal-norm product
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.SphereBands

namespace Quadric

variable {d t k M : ℕ}

theorem intersect {P Q : Poly} (hp : ev 0 P ≠ 0) (hq : ev 1 Q ≠ 0) :
    ∃ z : ℂ, ev z P ≠ 0 ∧ ev z Q ≠ 0 := by
  have hp' : P ≠ 0 := by intro h; apply hp; rw [h, map_zero]
  have hq' : Q ≠ 0 := by intro h; apply hq; rw [h, map_zero]
  by_contra! hn
  apply mul_ne_zero hp' hq'
  apply MvPolynomial.funext
  intro z
  rw [map_zero, map_mul]
  have hz : z = fun _ => z () := by funext u; cases u; rfl
  change eval z P * eval z Q = 0
  rw [hz]
  by_cases he : ev (z ()) P = 0
  · exact mul_eq_zero_of_left he _
  exact mul_eq_zero_of_right _ (hn _ he)

/-- Every pair of equal-norm tuples on the unit level can be connected
with polynomial coordinates, allowing a single moving common value. -/
theorem tuple_arc (hd : 3 ≤ d) {x y : Fin t → Fin d → ℂ}
    (hx : ∀ i, x i ∈ level 1) (hy : ∀ i, y i ∈ level 1) :
    ∃ (p : Fin t → Fin d → Poly) (s : Poly),
      (∀ i l, ev 0 (p i l) = x i l) ∧ (∀ i l, ev 1 (p i l) = y i l) ∧
      ∀ z i, (fun l => ev z (p i l)) ∈ level ((ev z s)^2) := by
  let a := fun i => Classical.choice (arc hd (x := x i) (y := y i) (hx i) (hy i))
  let r := fun i => ∏ j ∈ univ.erase i, (a j).s
  let p := fun i l => r i * (a i).p l
  refine ⟨p, ∏ i, (a i).s, ?_, ?_, ?_⟩
  · intro i l
    simp [p, r, Arc.s0, Arc.start]
  · intro i l
    simp [p, r, Arc.s1, Arc.finish]
  intro z i
  change q (fun l => ev z (p i l)) = _
  simp only [p, map_mul]
  rw [scale, (a i).norm, ← mul_pow, ← map_mul]
  rw [show r i * (a i).s = ∏ j, (a j).s from prod_erase_mul _ _ (mem_univ i)]

theorem nonempty_intersection (F G : ProductForm d k M t) :
    ∃ (u : ℂ) (x : Fin t → Fin d → ℂ) (w : Fin k × Fin M → ℂ),
      (∀ i, x i ∈ level u) ∧
      aeval (join (Function.uncurry x) w) (F.P * G.P) ≠ 0 := by
  obtain ⟨x, w, hx, hf⟩ := F.at_level one_ne_zero
  obtain ⟨y, v, hy, hg⟩ := G.at_level one_ne_zero
  obtain ⟨p, s, h0, h1, hn⟩ := tuple_arc F.dimension hx hy
  let a : Fin k × Fin M → Poly := fun j => (1-X ()) * C (w j) + X () * C (v j)
  let g : Variables d k M t → Poly :=
    Sum.elim (fun ij => p ij.1 ij.2) a
  let H := fun P : MvPolynomial (Variables d k M t) ℚ =>
    eval₂Hom C g (MvPolynomial.map (algebraMap ℚ ℂ) P)
  have he (z : ℂ) (P : MvPolynomial (Variables d k M t) ℚ) :
      ev z (H P) = aeval (join (Function.uncurry (fun i l => ev z (p i l)))
        (fun j => ev z (a j))) P := by
    unfold H ev
    rw [eval_section, ← eval_complex]
    congr 2
    funext i
    cases i <;> rfl
  have hF : ev 0 (H F.P) ≠ 0 := by
    rw [he]
    simpa [h0, a] using hf
  have hG : ev 1 (H G.P) ≠ 0 := by
    rw [he]
    simpa [h1, a] using hg
  obtain ⟨z, hz, hz'⟩ := intersect hF hG
  rw [he] at hz hz'
  refine ⟨_, fun i l => ev z (p i l), fun j => ev z (a j), hn z, ?_⟩
  rw [map_mul]
  exact mul_ne_zero hz hz'

end Quadric

namespace ProductForm

variable {d k M t : ℕ}

/-- Common principal open obtained without an irreducibility assumption. -/
def product (F G : ProductForm d k M t) : ProductForm d k M t where
  P := F.P * G.P
  dimension := F.dimension
  weight := F.weight + G.weight
  homogeneous := by
    intro x w c
    rw [map_mul, F.homogeneous, G.homogeneous, pow_add, map_mul]
    ring
  proper := Quadric.nonempty_intersection F G

theorem product_value (F G : ProductForm d k M t) (x : Fin t → Fin d → ℤ)
    (w : Parameters k M) : (F.product G).value x w = F.value x w * G.value x w :=
  map_mul _ _ _

end ProductForm

end BeyondBox.SphereBands
