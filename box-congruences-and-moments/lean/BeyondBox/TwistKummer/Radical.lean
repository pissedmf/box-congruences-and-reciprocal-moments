module

public import BeyondBox.TwistKummer.Supported
public import BeyondBox.RadicalBound.Truncate
public import Mathlib.Tactic.Positivity

/-!
# From logarithmic density to uniform bounds for real cutoffs
-/

@[expose] public section

noncomputable section

open Finset Filter Asymptotics Real
open scoped Classical

namespace BeyondBox.TwistKummer

open BeyondBox.RadicalBound

variable {V : Type*} {height w : V → ℝ} {F : V → ℕ} {n : ℕ}

/-- Upper bounds on boxes imply the same estimate on dyadic shells. -/
theorem BoxBound.shell (h : BoxBound height w) : ShellBound height w := by
  intro ε he
  obtain ⟨C, hc, hb⟩ := h ε he
  refine ⟨4 * C * (2:ℝ)^ε, by positivity, ?_⟩
  intro H Y hH hY S hS
  refine (hb (2*H) Y (by linarith) hY S (fun v hv ↦
    ⟨(hS v hv).2.1.le, (hS v hv).2.2⟩)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ H)]
  have hp : 0 ≤ C * 2^ε * H^ε := by positivity
  have heq : (2*H)^2 / Y = 4*(H^2/Y) := by ring
  rw [heq]
  linarith only [hp]

/-- One estimate covers all heights below H. This avoids a logarithm
from summing dyadic intervals when the threshold is fixed. -/
theorem box_of_density (g : Growth height F n) (hd : Density height F n 2)
    {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ x, score height F n 2 x ≤ 2 * log (height x) + A - log (w x)) :
    BoxBound height w := by
  intro ε he
  obtain ⟨C, hc, hh⟩ := hd ε he
  refine ⟨C * exp A, by positivity, ?_⟩
  intro H Y hH hY S hS
  have hH' : 0 < H := by linarith
  have hY' : 0 < Y := by linarith
  have hp' : 0 < H^2 / Y := by positivity
  have hb : 1 ≤ 1 + H^2 / Y := by linarith
  specialize hh (log H) (log (1 + H^2 / Y) + A) (Real.log_nonneg hH)
    (add_nonneg (Real.log_nonneg hb) hA) S
  have hr : log (H^2 / Y) ≤ log (1 + H^2 / Y) := log_le_log hp' (by linarith)
  rw [log_div (pow_ne_zero _ hH'.ne') hY'.ne', log_pow, Nat.cast_ofNat] at hr
  have h := hh (by
    intro x hx
    have ht := log_le_log (g.height_pos x) (hS x hx).1
    have hw := log_le_log hY' (hS x hx).2
    exact ⟨ht, by linarith only [hr, hs x, ht, hw]⟩)
  rw [exp_add, exp_add, exp_log (by linarith : 0 < 1 + H^2 / Y), mul_comm ε,
    ← Real.rpow_def_of_pos hH'] at h
  exact h.trans_eq (by ring)

theorem radical_box (g : Growth height F n) (hd : Density height F n 2) :
    BoxBound height (weight height F n) := by
  refine box_of_density g hd (A := 0) le_rfl fun x ↦ ?_
  rw [g.log_weight (j := 2), Nat.cast_ofNat]
  linarith

theorem radical_shell (g : Growth height F n) (hd : Density height F n 2) :
    ShellBound height (weight height F n) :=
  (radical_box g hd).shell

variable {k m : V → ℕ}

theorem square_box (g : Growth height F n) (hd : Density height F n 2)
    (hf : ∀ x, F x = k x * m x ^ 2) : BoxBound height (fun x ↦ m x) := by
  refine box_of_density g hd g.nonneg fun x ↦ ?_
  have hs := g.score_square (j := 2) hf x
  norm_num only [Nat.cast_ofNat] at hs
  linarith only [hs]

theorem square_shell (g : Growth height F n) (hd : Density height F n 2)
    (hf : ∀ x, F x = k x * m x ^ 2) : ShellBound height (fun x ↦ m x) :=
  (square_box g hd hf).shell

/-- D06, Corollary on large parameters. The proof already works for n > 4. -/
theorem high_tail (g : Growth height F n) (hd : Density height F n 2)
    (hp : Pointwise height F n 2) (hf : ∀ x, F x = k x * m x ^ 2) (hn : 4 < n) :
    HighTail n height (fun x ↦ k x) := by
  intro ξ hξ
  obtain ⟨η, C, hη, -, hs⟩ := hd.high_tail hp g hf (by decide) hn hξ
  refine ⟨η, hη, ?_⟩
  intro S hS
  refine IsBigO.of_bound C ?_
  filter_upwards [hS, eventually_ge_atTop 1] with T ht hT
  have he := hs T hT (S T) (by
    intro x hx
    refine ⟨(ht x hx).2, ?_⟩
    rw [Real.rpow_natCast]
    exact (ht x hx).1)
  have htp : 0 < T := by linarith
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (S T).card),
    abs_of_pos (Real.rpow_pos_of_pos htp _), Nat.cast_ofNat] using he

/-- D06, the quartic case with an arbitrary polynomial height cap.
The two-parameter density theorem can be used directly at this endpoint. -/
theorem quartic (g : Growth height F 4) (hd : Density height F 4 2)
    (hf : ∀ x, F x = k x * m x ^ 2) {M A ε : ℝ} (hM : 0 ≤ M) (hA : 1 ≤ A) (he : 0 < ε)
    {S : ℝ → Finset V}
    (hS : ∀ᶠ X in atTop, ∀ v ∈ S X, (k v : ℝ) ≤ X ∧ height v ≤ A * X ^ M) :
    (fun X ↦ ((S X).card : ℝ)) =O[atTop] fun X ↦ X ^ (1/2 + ε) := by
  let δ := ε / (M + 1)
  have hδ : 0 < δ := div_pos he (by linarith)
  have hm : δ * (M + 1) = ε := div_mul_cancel₀ _ (by linarith)
  obtain ⟨C, hc, hb⟩ := hd δ hδ
  refine IsBigO.of_bound (C * exp (g.cost / 2 + δ * log A)) ?_
  filter_upwards [hS, eventually_ge_atTop 1] with X hx hX
  have hxp : 0 < X := by linarith
  have ha : 0 < A := by linarith
  have hl := Real.log_nonneg hX
  have hla := Real.log_nonneg hA
  have hg := g.nonneg
  have h := hb (log A + M * log X) (log X / 2 + g.cost / 2)
    (by positivity) (by positivity) (S X) (by
      intro v hv
      constructor
      · have ht := log_le_log (g.height_pos v) (hx v hv).2
        rwa [log_mul ha.ne' (rpow_pos_of_pos hxp M).ne', log_rpow hxp] at ht
      · have hk : 0 < (k v : ℝ) := by exact_mod_cast (g.factors_pos hf v).1
        have hs := g.score_kernel (j := 2) hf v
        norm_num at hs
        linarith only [hs, log_le_log hk (hx v hv).1])
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hxp _)]
  apply h.trans
  rw [mul_assoc, Real.rpow_def_of_pos hxp, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [exp_le_exp]
  linarith only [congrArg (fun t ↦ t * log X) hm, mul_nonneg hδ.le hl]

end BeyondBox.TwistKummer
