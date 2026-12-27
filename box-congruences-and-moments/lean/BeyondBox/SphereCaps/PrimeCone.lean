module

public import BeyondBox.SphereCaps.Reflection
public import BeyondBox.SphereBands.Dense
public import Mathlib.RingTheory.Nullstellensatz

/-!
# The reduced equal-norm cone has prime vanishing ideal
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BeyondBox.SphereBands BeyondBox.SphereBands.Quadric
open scoped Classical

namespace BeyondBox.SphereCaps

namespace Form

variable (Q : Form) {t : ℕ}

def cone (t : ℕ) : Set (Fin t × Fin 3 → ℂ) :=
  {x | ∃ a : ℂ, ∀ i, Q.q (fun k => x (i,k)) = a}

/-- Coordinatewise arcs can be synchronized by the product of all norm
factors. An additional scalar interpolation restores the original end. -/
theorem tuple_path {x y : Fin t × Fin 3 → ℂ} {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : ∀ i, Q.q (fun k => x (i,k)) = a)
    (hy : ∀ i, Q.q (fun k => y (i,k)) = b) :
    ∃ p : Fin t × Fin 3 → Parameter, (fun i => ev 0 (p i)) = x ∧
      (fun i => ev 1 (p i)) = y ∧ ∀ s, (fun i => ev s (p i)) ∈ Q.cone t := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) (show 0 < 2 by decide)
  have hz' : z ≠ 0 := by
    intro he
    exact (div_ne_zero ha hb) (by rw [← hz,he]; norm_num)
  have he (i : Fin t) : Q.q (fun k => x (i,k)) = Q.q (fun k => z*y (i,k)) := by
    rw [hx,Q.q_scale,hy,hz,div_mul_cancel₀ _ hb]
  choose p u start finish u₀ u₁ norm using fun i => Q.arc (he i)
  let r := fun i => ∏ j ∈ univ.erase i, u j
  let m : Parameter := 1-X () + X () * C (z⁻¹)
  let path : Fin t × Fin 3 → Parameter := fun i => m * (r i.1 * p i.1 i.2)
  refine ⟨path,?_,?_,?_⟩
  · funext i
    simp [path,m,r,start,u₀]
  · funext i
    simp [path,m,r,finish,u₁,inv_mul_cancel_left₀ hz']
  intro s
  refine ⟨ev s m ^ 2 * (ev s (∏ j, u j) ^ 2 * a),fun i => ?_⟩
  simp only [path,map_mul]
  rw [Q.q_scale,Q.q_scale,norm,hx,← mul_assoc (ev s (r i)^2),← mul_pow,← map_mul]
  rw [show r i * u i = ∏ j, u j from prod_erase_mul _ _ (mem_univ i)]

/-- Two nonempty principal opens meet, for arbitrary complex coefficients.
There is no homogeneity hypothesis in this affine statement. -/
theorem intersect_opens {P G : MvPolynomial (Fin t × Fin 3) ℂ}
    (hp : ∃ x ∈ Q.cone t, eval x P ≠ 0) (hg : ∃ y ∈ Q.cone t, eval y G ≠ 0) :
    ∃ x ∈ Q.cone t, eval x (P*G) ≠ 0 := by
  obtain ⟨_,⟨_,he⟩,hn⟩ := hp
  obtain ⟨x,a,ha,hx,hp⟩ := avoid_zero_value _ Q.move he hn
  obtain ⟨_,⟨_,he⟩,hn⟩ := hg
  obtain ⟨y,b,hb,hy,hg⟩ := avoid_zero_value _ Q.move he hn
  obtain ⟨p,h₀,h₁,hs⟩ := Q.tuple_path ha hb hx hy
  let f (F : MvPolynomial (Fin t × Fin 3) ℂ) : Parameter := eval₂Hom C p F
  have he (s : ℂ) (F : MvPolynomial (Fin t × Fin 3) ℂ) :
      ev s (f F) = eval (fun i => ev s (p i)) F := by
    unfold ev f
    rw [eval_section]
  have hp' : ev 0 (f P) ≠ 0 := by rw [he,h₀]; exact hp
  have hg' : ev 1 (f G) ≠ 0 := by rw [he,h₁]; exact hg
  obtain ⟨s,h₁,h₂⟩ := intersect hp' hg'
  refine ⟨_,hs s,?_⟩
  rw [map_mul,← he,← he]
  exact mul_ne_zero h₁ h₂

theorem cone_prime (t : ℕ) : (vanishingIdeal ℂ (Q.cone t)).IsPrime := by
  have h (F : MvPolynomial (Fin t × Fin 3) ℂ) :
      F ∉ vanishingIdeal ℂ (Q.cone t) ↔ ∃ x ∈ Q.cone t, eval x F ≠ 0 := by
    simp only [mem_vanishingIdeal_iff,aeval_eq_eval]
    push Not
    rfl
  constructor
  · intro ht
    have hn := (h 1).mpr ⟨0,⟨0,fun _ => Q.q_zero⟩,by simp⟩
    exact hn (by rw [ht]; exact Submodule.mem_top)
  intro P G hm
  by_contra! he
  exact (h _).mpr (Q.intersect_opens ((h _).mp he.1) ((h _).mp he.2)) hm

end Form

end BeyondBox.SphereCaps
