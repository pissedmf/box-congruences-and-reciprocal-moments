module

public import BeyondBox.TwistEuler.LocalFactor
public import BeyondBox.TwistEuler.Degree

/-!
# The regular Euler factor at the pole
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistEuler

open Real

variable {n : ℕ} {r : ℕ → Fin (n+1) → ℕ} {R : ℕ → ℕ → ℕ} {S : Finset ℕ} {p : ℕ}

open Filter

namespace PoleData

variable (D : PoleData r S) (R) (e : Bool) (ν : ℝ)

def delta (p : ℕ) (s : Fin (n+1) → ℝ) :=
  if p.Prime then log (G r R S e ν p s) + D.localLog p s else 0

def envelope (p : ℕ) : ℝ :=
  if p ∈ S then |log (G r R S e ν p 0)| + (n+1:ℝ)*8
  else (2152+(n+1:ℝ)*16) * ((p:ℝ)⁻¹)^2

def regular (s : Fin (n+1) → ℝ) :=
  initial r R S e * exp (∑' p, D.delta R e ν p s)

variable {R}

theorem summable_envelope (R : ℕ → ℕ → ℕ) :
    Summable (envelope (r := r) (S := S) R e ν) := by
  refine Summable.of_norm_bounded_eventually_nat
    (((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)).mul_left (2152+(n+1:ℝ)*16)) ?_
  filter_upwards [eventually_gt_atTop (S.sup id)] with p hp
  have hn : p ∉ S := fun hmem => hp.not_ge (le_sup (f := id) hmem)
  rw [envelope,ite_eq_right hn,Real.norm_eq_abs,inv_pow,abs_of_nonneg (by positivity)]

variable (h : Bounds r R S)
include h

theorem continuous_delta (p : ℕ) : Continuous (D.delta R e ν p) := by
  unfold delta
  by_cases hp : p.Prime
  · simp only [hp,ite_true]
    exact ((continuous_G e ν r R S p).log (fun s => (h.G_pos e ν p s).ne')).add
      (D.continuous_localLog hp)
  simp only [hp,ite_false]
  exact continuous_const

theorem norm_delta (p : ℕ) (s : Fin (n+1) → ℝ) :
    ‖D.delta R e ν p s‖ ≤ envelope (r := r) (S := S) R e ν p := by
  rw [Real.norm_eq_abs,delta,envelope]
  by_cases hp : p.Prime
  · rw [ite_eq_left hp]
    by_cases hs : p ∈ S
    · rw [ite_eq_left hs]
      refine (abs_add_le _ _).trans (add_le_add ?_ (D.localLog_bound hp s))
      simp [G,hp,hs]
    rw [ite_eq_right hs]
    have h1 := h.good_log_error e hp hs s
    have h2 : |D.localLog p s + alpha r p s| ≤ (n+1:ℝ)*16*((p:ℝ)⁻¹)^2 :=
      D.localLog_error hp hs s
    rw [G,ite_eq_left hp,ite_eq_right hs,← sub_add_cancel
      (log (1+theta r R S e p * beta r p s)) (alpha r p s),add_assoc,
      add_comm (alpha r p s),add_mul]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [ite_eq_right hp,abs_zero]
  split <;> positivity

theorem summable_delta (s : Fin (n+1) → ℝ) : Summable (fun p => D.delta R e ν p s) :=
  Summable.of_norm_bounded (summable_envelope e ν R) (fun p => D.norm_delta e ν h p s)

theorem continuous_regular : Continuous (D.regular R e ν) := by
  unfold regular
  exact continuous_const.mul (continuous_exp.comp (continuous_tsum
    (D.continuous_delta e ν h) (summable_envelope e ν R) (D.norm_delta e ν h)))

theorem regular_pos (s : Fin (n+1) → ℝ) : 0 < D.regular R e ν s :=
  mul_pos (h.initial_positive e) (exp_pos _)

end PoleData

end BeyondBox.TwistEuler
