module

public import BeyondBox.TwistEuler.Elementary

/-!
# Separating the degree-one prime ideal terms
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistEuler

open Real

variable {n : ℕ} {r : ℕ → Fin (n+1) → ℕ} {R : ℕ → ℕ → ℕ} {S : Finset ℕ} {p : ℕ}

open Filter
open scoped Topology

/-- A zero slot is padding. Nonzero slots list residue degrees with
multiplicity, one per distinct prime ideal above p. -/
def Z (d : ℕ → Fin 4 → ℕ) (p : ℕ) (t : ℝ) : ℝ :=
  if p.Prime then ∏ j, (rootQ p (d p j) t)⁻¹ else 1

/-- Data used internally for the argument. The last module constructs
these data from number fields and their usual Euler products. -/
structure PoleData (r : ℕ → Fin (n+1) → ℕ) (S : Finset ℕ) where
  degree : Fin (n+1) → ℕ → Fin 4 → ℕ
  degreeOne : ∀ i p, p.Prime → p ∉ S →
    (univ.filter fun j => degree i p j = 1).card = r p i
  z : Fin (n+1) → ℝ → ℝ
  residue : Fin (n+1) → ℝ
  posRes : ∀ i, 0 < residue i
  pole : ∀ i, Tendsto (fun s => s * z i s) (𝓝[>] 0) (𝓝 (residue i))
  euler : ∀ i t, 0 < t → HasProd (fun p => Z (degree i) p t) (z i t)

namespace PoleData

variable (D : PoleData r S)

def localLog (p : ℕ) (s : Fin (n+1) → ℝ) : ℝ :=
  ∑ i, ∑ j, log (rootQ p (D.degree i p j) (s i))

theorem continuous_localLog (hp : p.Prime) : Continuous (D.localLog p) := by
  unfold localLog
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact ((continuous_rootQ p (D.degree i p j)).comp (continuous_apply i)).log
    (fun s => (rootQ_pos hp _ _).ne')

theorem localLog_bound (hp : p.Prime) (s : Fin (n+1) → ℝ) :
    |D.localLog p s| ≤ (n+1:ℝ)*8 := by
  have hterm (d : ℕ) (t : ℝ) : |log (rootQ p d t)| ≤ 2 := by
    have hx := x_nonneg p t
    have hx' := x_le_half hp t
    have hi := inv_le_half hp
    have hi0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
    obtain ⟨ha,hb⟩ := abs_le.mp (rootQ_error hp d t)
    by_cases hd : d = 1
    · rw [ite_eq_left hd] at ha hb
      exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    rw [ite_eq_right hd] at ha hb
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  unfold localLog
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (n+1), ∑ _ : Fin 4, (2:ℝ) :=
      sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hterm _ _)
    _ = _ := by norm_num

theorem localLog_error (hp : p.Prime) (hs : p ∉ S) (s : Fin (n+1) → ℝ) :
    |D.localLog p s + ∑ i, (r p i:ℝ) * x p (s i)| ≤ (n+1:ℝ)*16*((p:ℝ)⁻¹)^2 := by
  have he (i : Fin (n+1)) :
      (r p i:ℝ) * x p (s i) = ∑ j, if D.degree i p j = 1 then x p (s i) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, D.degreeOne i p hp hs]
  unfold localLog
  simp_rw [he]
  rw [← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (n+1), ∑ _ : Fin 4, 4*((p:ℝ)⁻¹)^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_add_distrib]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => rootQ_error hp _ _)
    _ = _ := by simp; ring

end PoleData

end BeyondBox.TwistEuler
