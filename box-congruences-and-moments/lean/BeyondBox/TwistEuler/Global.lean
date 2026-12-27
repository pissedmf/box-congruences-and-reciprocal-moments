module

public import BeyondBox.TwistEuler.Correction

/-!
# Reassembling the regular and polar factors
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

namespace PoleData

variable (D : PoleData r S) (e : Bool) (ν : ℝ) (h : Bounds r R S)

private theorem exp_localLog (hp : p.Prime) (s : Fin (n+1) → ℝ) :
    exp (D.localLog p s) * (∏ i, Z (D.degree i) p (s i)) = 1 := by
  simp only [localLog,exp_sum,exp_log (rootQ_pos hp _ _),Z,hp,ite_true,prod_inv_distrib]
  exact mul_inv_cancel₀ (prod_pos (fun i _ => prod_pos (fun j _ => rootQ_pos hp _ _))).ne'

include h

theorem cancellation (p : ℕ) (s : Fin (n+1) → ℝ) :
    exp (D.delta R e ν p s) * (∏ i, Z (D.degree i) p (s i)) = G r R S e ν p s := by
  by_cases hp : p.Prime
  · rw [delta,ite_eq_left hp,exp_add,exp_log (h.G_pos e ν p s),mul_assoc,D.exp_localLog hp s,
      mul_one]
  simp [delta,G,Z,hp]

theorem product (s : Fin (n+1) → ℝ) (hs : ∀ i, 0 < s i) :
    HasProd (fun p => G r R S e ν p s)
      (exp (∑' p, D.delta R e ν p s) * ∏ i, D.z i (s i)) := by
  have h1 : HasProd (fun p => exp (D.delta R e ν p s)) (exp (∑' p, D.delta R e ν p s)) := by
    change Tendsto (fun a : Finset ℕ => ∏ p ∈ a, exp (D.delta R e ν p s)) atTop _
    refine (continuous_exp.continuousAt.tendsto.comp (D.summable_delta e ν h s).hasSum).congr' ?_
    exact Eventually.of_forall fun a => exp_sum a (fun p => D.delta R e ν p s)
  have h2 : HasProd (fun p => ∏ i, Z (D.degree i) p (s i)) (∏ i, D.z i (s i)) :=
    hasProd_prod (f := fun i p => Z (D.degree i) p (s i)) (fun i _ => D.euler i _ (hs i))
  simpa only [D.cancellation e ν h] using h1.mul h2

end PoleData

end BeyondBox.TwistEuler
