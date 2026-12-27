module

public import Mathlib.Topology.Algebra.Order.Polynomial
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Comparison of Hilbert growth after clearing a common denominator
-/

@[expose] public section

noncomputable section

open Polynomial Filter
open scoped Classical

namespace BeyondBox.FibreFamily

open scoped Topology

/-- The Hilbert polynomials of the projected affine space and the
ambient component, with the usual leading coefficient bound. -/
structure Profile (a b : ℕ → ℕ) (d : ℕ) where
  small : ℝ[X]
  large : ℝ[X]
  first : ∀ᶠ n : ℕ in atTop, small.eval (n : ℝ) = a n
  second : ∀ᶠ n : ℕ in atTop, large.eval (n : ℝ) = b n
  positive : ∀ n, 0 < a n
  dim : large.natDegree = small.natDegree
  pos : 0 < small.leadingCoeff
  pos' : 0 < large.leadingCoeff
  bezout : large.leadingCoeff ≤ d * small.leadingCoeff

theorem Profile.compare {a b : ℕ → ℕ} {d : ℕ} (H : Profile a b d)
    (u : ℕ) : ∃ t, b (t+u) < (d+1)*a t := by
  let p := H.large.comp (X + C (u:ℝ))
  have hp : p.leadingCoeff = H.large.leadingCoeff := by
    dsimp only [p]
    rw [leadingCoeff_comp (ne_zero_of_eq_one (natDegree_X_add_C _)),leadingCoeff_X_add_C,one_pow,mul_one]
  have hp' : p ≠ 0 := leadingCoeff_ne_zero.mp (hp.symm ▸ H.pos'.ne')
  have hq : H.small ≠ 0 := leadingCoeff_ne_zero.mp H.pos.ne'
  have hd : p.degree = H.small.degree := by
    rw [degree_eq_natDegree hp',degree_eq_natDegree hq]
    rw [show p = H.large.comp (X + C (u:ℝ)) from rfl,natDegree_comp,natDegree_X_add_C,mul_one,H.dim]
  have lim : Tendsto (fun n : ℕ => p.eval (n:ℝ) / H.small.eval (n:ℝ)) atTop
      (𝓝 (p.leadingCoeff / H.small.leadingCoeff)) :=
    (p.div_tendsto_atTop_leadingCoeff_div_of_degree_eq hd).comp
      tendsto_natCast_atTop_atTop
  have hb : p.leadingCoeff / H.small.leadingCoeff < ((d+1:ℕ):ℝ) := by
    rw [hp,div_lt_iff₀ H.pos,Nat.cast_add,Nat.cast_one]
    linarith [H.bezout,H.pos]
  have ha : Tendsto (fun n : ℕ => n+u) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n u) tendsto_id
  obtain ⟨t,h,h₁,h₂⟩ := ((lim.eventually (gt_mem_nhds hb)).and
    (H.first.and (ha.eventually H.second))).exists
  have ht : p.eval (t:ℝ) / H.small.eval (t:ℝ) < ((d+1:ℕ):ℝ) := h
  have he : p.eval (t:ℝ) = (b (t+u):ℝ) := by
    dsimp only [p]
    rw [eval_comp,eval_add,eval_X,eval_C,← Nat.cast_add]
    exact h₂
  rw [he,h₁,div_lt_iff₀ (Nat.cast_pos.mpr (H.positive t))] at ht
  exact ⟨t,by exact_mod_cast ht⟩

end BeyondBox.FibreFamily
