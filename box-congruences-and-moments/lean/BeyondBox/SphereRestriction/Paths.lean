module

public import BeyondBox.SphereRestriction.Orthogonality

/-!
# Torus paths, arclength and the velocity of a Fourier phase
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

/-!
Paths are given on the real line, with the derivative and unit speed conditions
required only on the measured interval. The velocity need only be Lipschitz there.
-/

variable {d : ℕ} {R T K : ℝ}

/-- A real lift with unit speed on the arclength interval `[0,T]`. -/
structure UnitPath (d : ℕ) (T K : ℝ) where
  y : ℝ → Fin d → ℝ
  v : ℝ → Fin d → ℝ
  position : ∀ j, Continuous (fun t => y t j)
  velocity : ∀ j, Continuous (fun t => v t j)
  tangent : ∀ t ∈ Set.Icc (0:ℝ) T, ∀ j, HasDerivAt (fun r => y r j) (v t j) t
  speed : ∀ t ∈ Set.Icc (0:ℝ) T, ∑ j, (v t j) ^ 2 = 1
  turn : ∀ t ∈ Set.Icc (0:ℝ) T, ∀ s ∈ Set.Icc (0:ℝ) T, ∀ j,
    |v t j - v s j| ≤ K * |t - s|

/-- A unit segment is a path with constant velocity. -/
def segment (p w : Fin d → ℝ) (hw : ∑ j, (w j) ^ 2 = 1) : UnitPath d 1 0 where
  y t j := p j + t * w j
  v _ j := w j
  position _ := by fun_prop
  velocity _ := continuous_const
  tangent t _ j := by
    simpa using ((hasDerivAt_id' t).mul_const (w j)).const_add (p j)
  speed _ _ := hw
  turn _ _ _ _ _ := by simp

/-- Real pairing with a lattice frequency. -/
def pair (v : Fin d → ℝ) (n : Fin d → ℤ) : ℝ := ∑ j, v j * (n j : ℝ)

/-- A finite toral Fourier expansion, evaluated on a real lift. -/
def eigen (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (y : Fin d → ℝ) : ℂ :=
  ∑ n ∈ A, c n * wave (pair y n)

lemma coord_le_radius {n : Fin d → ℤ} (hn : ∑ j, (n j : ℝ)^2 = R^2)
    (hR : 0 ≤ R) (j : Fin d) : |(n j : ℝ)| ≤ R := by
  have h := single_le_sum (f := fun j => (n j : ℝ)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)
  rw [hn] at h
  nlinarith [sq_abs (n j : ℝ)]

namespace UnitPath

variable (γ : UnitPath d T K)

lemma projected_velocity {n : Fin d → ℤ} (hn : ∑ j, (n j : ℝ)^2 = R^2)
    (hR : 0 ≤ R) (hK : 0 ≤ K) {t s : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) T) (hs : s ∈ Set.Icc (0:ℝ) T) :
    |pair (γ.v t) n - pair (γ.v s) n| ≤ d * (K * |t - s| * R) := by
  unfold pair
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |γ.v t j * (n j:ℝ) - γ.v s j * (n j:ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, K * |t-s| * R := by
      refine sum_le_sum fun j _ => ?_
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (γ.turn t ht s hs j) (coord_le_radius hn hR j)
        (abs_nonneg _) (by positivity)
    _ = _ := by simp

lemma phase_deriv (n : Fin d → ℤ) {a L s : ℝ} (hs : L*s+a ∈ Set.Icc (0:ℝ) T) :
    HasDerivAt (fun u => pair (γ.y (L*u+a)) n) (L * pair (γ.v (L*s+a)) n) s := by
  have h : HasDerivAt (fun t => pair (γ.y t) n) (pair (γ.v (L*s+a)) n) (L*s+a) := by
    exact HasDerivAt.fun_sum (A := fun j t => γ.y t j * (n j : ℝ))
      (u := univ) (A' := fun j => γ.v (L*s+a) j * (n j : ℝ))
      (fun j _ => (γ.tangent _ hs j).mul_const _)
  have h' : HasDerivAt (fun u => L*u+a) L s := by
    simpa using ((hasDerivAt_id' s).const_mul L).add_const a
  rw [mul_comm L (pair _ _)]
  exact h.comp s h'

lemma continuous_eigen (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    Continuous (fun t => eigen A c (γ.y t)) := by
  have h := γ.position
  unfold eigen pair
  fun_prop

end UnitPath

end BeyondBox.SphereRestriction
