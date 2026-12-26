module

public import BeyondBox.Targets.Expansion

/-!
# Uniform relative error for the smaller moduli
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Thin
open scoped Topology

namespace Targets

variable {a z : ℤ} {q h i j k d m n u v : ℕ} {x y A B C X ε ρ η θ δ H : ℝ} {r : ℚ}

private theorem minor (hC : 0 < C) (hθ : 0 < θ) (hs : θ ≤ 1/2)
    (hl : 8*θ ≤ η) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ X * exp (θ*log X) →
      ∀ M K : ℝ, 0 ≤ M → M ≤ C*X → exp (η*log X) ≤ K →
      (M/q+1) * (X*q.divisors.card + q*height q) * (q*height q) < ε*K*X^2 := by
  let A := Tail.cost (θ/2)
  have ha : 0 < A := by unfold A Tail.cost; positivity
  have hc := tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (2:ℝ),
    hc.eventually (absorb (c:=12) hθ zero_lt_one),
    hc.eventually (eventually_gt_atTop ((C+1)*(A+1)/ε/θ))] with X hx hlog hlarge
  intro q hq htop M K hm hu hk
  have hx' : 0 < X := by linarith
  have hX := log_nonneg (show 1 ≤ X by linarith)
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  let D := exp (θ*log X)
  have hd : 1 ≤ D := one_le_exp (by positivity)
  have hd' : 0 < D := by unfold D; positivity
  have ht : D ≤ X := by
    apply (exp_le_exp.mpr (show θ*log X ≤ log X by nlinarith)).trans_eq (exp_log hx')
  have hq2 : (q:ℝ) ≤ X^2 := htop.trans (by rw [sq]; gcongr)
  have hg : height q ≤ D := by
    have h := log_le_log (by positivity) (show 1+(q:ℝ) ≤ X^3 by nlinarith [sq_nonneg (X-2)])
    rw [log_pow] at h
    norm_num at h hlog
    unfold height D
    linarith
  have htau : (q.divisors.card:ℝ) ≤ A*D := by
    refine (Tail.pointwise hq (half_pos hθ) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) ha.le)
    have h := log_le_log hp hq2
    rw [log_pow] at h
    norm_num at h
    nlinarith
  have h₁ : M+q ≤ (C+1)*X*D := by nlinarith [mul_le_mul_of_nonneg_left hd (mul_pos hC hx').le]
  have h₂ : X*q.divisors.card + q*height q ≤ (A+1)*X*D^2 := by
    refine (add_le_add (mul_le_mul_of_nonneg_left htau hx'.le)
      (mul_le_mul htop hg (Targets.hp q) (by positivity))).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ A*X*D by positivity)]
  have h₃ : (C+1)*(A+1)*D^4 < ε*K := by
    have ht₁ : (C+1)*(A+1) < ε*D := by
      rw [div_lt_iff₀ hθ,div_lt_iff₀ he] at hlarge
      unfold D
      nlinarith [add_one_le_exp (θ*log X)]
    have ht₂ : D*D^4 ≤ K := by
      unfold D
      rw [← Real.exp_natCast_mul,← exp_add]
      refine (exp_le_exp.mpr ?_).trans hk
      norm_num
      nlinarith
    exact (mul_lt_mul_of_pos_right ht₁ (by positivity)).trans_le
      (by rw [mul_assoc]; gcongr)
  calc
    _ = (M+q) * (X*q.divisors.card + q*height q) * height q := by field_simp
    _ ≤ ((C+1)*X*D) * ((A+1)*X*D^2) * D :=
      mul_le_mul (mul_le_mul h₁ h₂ (by have := Targets.hp q; positivity) (by positivity))
        hg (Targets.hp q) (by positivity)
    _ = ((C+1)*(A+1)*D^4)*X^2 := by ring
    _ < _ := mul_lt_mul_of_pos_right h₃ (by positivity)

theorem short (hC : 0 < C) (hθ : 0 < θ) (hs : θ ≤ 1/2)
    (hl : 8*θ ≤ η) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℚ, (r.den:ℝ) ≤ n * exp (θ*log n) →
      ∀ m k : ℕ, (m:ℝ) ≤ C*n → exp (η*log n) ≤ k → ∀ z : ℤ,
      |(r.den:ℝ)*block r.num z r.den m n k - (k:ℝ)*m*n| < ε*k*(n:ℝ)^2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (minor hC hθ hs hl he)]
    with n hn r hr m k hm hk z
  let _ : NeZero r.den := ⟨r.den_pos.ne'⟩
  exact (completion (reduced r) z m n k).trans_lt
    (hn _ r.den_pos hr _ _ (Nat.cast_nonneg _) hm hk)

end Targets

end BeyondBox.Pairs
