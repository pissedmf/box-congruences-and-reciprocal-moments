module

public import BeyondBox.TwistEuler.LocalSum
public import BeyondBox.TwistEuler.Products

/-!
# From a prime Euler product to the exact profile sum
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistEuler

open Real

variable {n : ℕ} {r : ℕ → Fin (n+1) → ℕ} {R : ℕ → ℕ → ℕ} {S : Finset ℕ} {p : ℕ}

open BeyondBox.TwistDirections

variable (e : Bool) (ν : ℝ) (s : Fin (n+1) → ℝ)

private theorem damping_eq (q : P n S) :
    (∏ p ∈ q.val.support, damping S ν s p (q.val p)) =
      (m0 q:ℝ)^ν * ∏ i, exp (-s i * log (mi q i)) := by
  have hg (i : Fin (n+1)) :
      exp (-s i * log (mi q i)) =
      ∏ p ∈ q.val.support, if p ∉ S ∧ (q.val p).i = i then
        exp (-s i * log ((p:ℝ)^(q.val p).h)) else 1 := by
    rw [mi,Nat.cast_prod,log_prod,mul_sum,exp_sum]
    · refine prod_congr rfl fun p _ => ?_
      split <;> simp
    · intro p hp
      have hp' := (q.property p hp).1.pos
      split <;> positivity
  simp_rw [hg]
  rw [m0,Nat.cast_prod,← finsetProd_rpow _ _ (by intros; positivity),
    Finset.prod_comm (s := univ),← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ S <;> simp [damping,hp]

theorem term_eq (q : P n S) :
    term mi (tilt m0 ν (weights r R S e)) s q =
      initial r R S e * q.val.prod (localTerm r R S e ν s) := by
  rw [term,tilt,weights_eq,mul_assoc,← damping_eq,mul_assoc]
  congr 1
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [localTerm,ite_eq_right (Finsupp.mem_support_iff.mp hp),ite_eq_left (q.property p hp)]

private theorem valid_support :
    Function.support (fun q : ℕ →₀ State n => q.prod (localTerm r R S e ν s)) ⊆
      {q : ℕ →₀ State n | ∀ p ∈ q.support, Valid S p (q p)} := by
  intro q hq p hp
  by_contra hn
  apply hq
  apply prod_eq_zero hp
  simp [localTerm,Finsupp.mem_support_iff.mp hp,hn]

theorem Bounds.series_of_product (h : Bounds r R S) (hν : ν < 1)
    (hs : ∀ i, 0 < s i) {c : ℝ} (hc : HasProd (fun p => G r R S e ν p s) c) :
    HasSum (term mi (tilt m0 ν (weights r R S e)) s) (initial r R S e * c) := by
  have ha := euler_sum (localTerm r R S e ν s) (fun p => G r R S e ν p s)
    (localTerm_zero e ν s) (h.localTerm_nonneg e ν s) (h.local_hasSum e ν hν s hs) hc
  have hb := (hasSum_subtype_iff_of_support_subset (valid_support e ν s)).mpr ha
  rw [show term mi (tilt m0 ν (weights r R S e)) s =
    (fun q : P n S => initial r R S e * q.val.prod (localTerm r R S e ν s)) from
    funext (term_eq e ν s)]
  exact hb.mul_left (initial r R S e)

end BeyondBox.TwistEuler
