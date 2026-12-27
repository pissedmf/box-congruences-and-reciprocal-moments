module

public import BeyondBox.TwistEuler.LocalData

/-!
# The single-prime coefficients of the two profiles
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistEuler

open Real

variable {n : ℕ} {r : ℕ → Fin (n+1) → ℕ} {R : ℕ → ℕ → ℕ} {S : Finset ℕ} {p : ℕ}

variable (r R S) (e : Bool)

def initial : ℝ := if e then ∏' p, z0 r R S p else 1

def coefficient (p : ℕ) (x : State n) : ℝ :=
  if e then localA r R S p x else localB r R S p x

def weights (q : P n S) : ℝ := if e then a r R q else b r R q

def theta (p : ℕ) : ℝ :=
  if e then (1-(p:ℝ)⁻¹)*(1-((p:ℝ)⁻¹)^2) / z0 r R S p else 1

variable {r R S}

theorem weights_eq (q : P n S) :
    weights r R S e q = initial r R S e *
      ∏ p ∈ q.val.support, coefficient r R S e p (q.val p) := by
  cases e <;> simp [weights,a,b,initial,coefficient]

theorem coefficient_good (hs : p ∉ S) (i : Fin (n+1)) (k : ℕ) :
    coefficient r R S e p (.on i k) =
      theta r R S e p * (r p i:ℝ) * ((p:ℝ)⁻¹)^(k+1) := by
  have hn : State.on i k ≠ 0 := by intro h; cases h
  cases e <;>
    simp [coefficient,localA,localExact,theta,localB,hn,hs,inv_pow,div_eq_mul_inv]
  ring

namespace Bounds

variable (h : Bounds r R S)
include h

theorem initial_positive : 0 < initial r R S e := by
  cases e <;> simp [initial,h.initial_pos]

theorem theta_bound (hp : p.Prime) (hs : p ∉ S) :
    0 ≤ theta r R S e p ∧ theta r R S e p ≤ 4 ∧
      |theta r R S e p - 1| ≤ 12 * (p:ℝ)⁻¹ := by
  cases e
  · simp [theta]
  simp only [theta,ite_true]
  let x := (p:ℝ)⁻¹
  have hx : x ≤ 1/2 := inv_le_half hp
  have hn : 0 ≤ x := by unfold x; positivity
  have hz := h.lower hp hs
  have h0 := h.z0_pos p
  have h1 : 0 ≤ 1-x := by linarith
  have h2 : 0 ≤ 1-x^2 := by nlinarith
  change 0 ≤ (1-x)*(1-x^2)/_ ∧ (1-x)*(1-x^2)/_ ≤ 4 ∧ |(1-x)*(1-x^2)/_ - 1| ≤ 12*x
  refine ⟨by positivity, (div_le_iff₀ h0).mpr ?_, ?_⟩
  · nlinarith [mul_nonneg hn h2]
  rw [div_sub_one h0.ne',abs_div,abs_of_pos h0]
  apply (div_le_iff₀ h0).mpr
  have he := abs_le.mp (h.zero_error hp hs)
  change - (5 * x^2) ≤ _ ∧ z0 r R S p - 1 ≤ 5 * x^2 at he
  have ht := mul_le_mul_of_nonneg_left hz hn
  have h3 : (1-x)*(1-x^2) ≤ 1 := by nlinarith [mul_nonneg hn h2]
  have h4 : 1 - (x + x^2) ≤ (1-x)*(1-x^2) := by nlinarith [mul_nonneg hn (sq_nonneg x)]
  have hu : z0 r R S p ≤ 1 := by
    rw [good_zero hp hs]
    change 1 - x^2 - (1-x)*x^2*_ ≤ 1
    have hg : 0 ≤ (1-x)*x^2*(∑ i, (r p i:ℝ)) := by positivity
    linarith [sq_nonneg x]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem bad_exact (hp : p.Prime) (hs : p ∈ S) (x : State n) (hx : x ≠ 0) :
    0 ≤ localExact r R S p x ∧ localExact r R S p x ≤ (R p x.h:ℝ)/(p:ℝ)^x.h := by
  let k := x.h
  have hk : 0 < k := x.h_pos hx
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p:ℝ) := by linarith
  have hz : 0 ≤ 1-(p:ℝ)⁻¹ := by linarith [inv_le_half hp]
  have hl : (R p (k+1):ℝ) ≤ (p:ℝ)^2 * R p k := by exact_mod_cast h.lift p hp hs k hk
  simp only [localExact,hs,ite_true,density,show x.h ≠ 0 from hk.ne',Nat.succ_ne_zero,ite_false,
    rootCount,mul_add,mul_one,pow_add,pow_mul]
  change 0 ≤ _ ∧ _ ≤ (R p k:ℝ)/(p:ℝ)^k
  constructor
  · apply mul_nonneg (by positivity)
    apply sub_nonneg.mpr
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hp'.le) (sub_nonneg.mpr hl)]
  · refine (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)).trans ?_
    rw [← pow_mul, two_mul, pow_add]
    unfold k
    field_simp
    nlinarith [show (0:ℝ) ≤ R p x.h by positivity]

end Bounds

end BeyondBox.TwistEuler
