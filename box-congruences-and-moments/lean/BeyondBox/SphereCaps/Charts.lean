module

public import BeyondBox.SphereCaps.Form
public import BeyondBox.SphereBands.Cone
public import Mathlib.Tactic.LinearCombination

/-!
# Local coordinate tests on the affine cone
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.SphereBands
open scoped Classical

namespace BeyondBox.SphereCaps

namespace Form

variable (Q : Form) {t : ℕ}

theorem euler (v : Vec ℂ) : ∑ i, v i * Q.grad v i = 2 * Q.q v := by
  have h := Q.q_sub v v
  rw [sub_self,q_zero] at h
  rw [show (∑ i, v i * Q.grad v i) = ∑ i, Q.grad v i * v i from
      sum_congr rfl fun i _ => mul_comm _ _]
  linear_combination h

theorem grad_complex_zero (x : Vec ℂ) (h : Q.grad x = 0) : x = 0 := by
  have hr : Q.grad (fun i => (x i).re) = 0 := by
    funext i
    have hi := congrArg Complex.re (congrFun h i)
    simpa [grad,Complex.re_sum,Complex.mul_re] using hi
  have hi : Q.grad (fun i => (x i).im) = 0 := by
    funext i
    have hi := congrArg Complex.im (congrFun h i)
    simpa [grad,Complex.im_sum,Complex.mul_im] using hi
  have hre : (fun i => (x i).re) = 0 := by_contra fun h' => Q.grad_nonzero h' hr
  have him : (fun i => (x i).im) = 0 := by_contra fun h' => Q.grad_nonzero h' hi
  exact funext fun i => Complex.ext (congrFun hre i) (congrFun him i)

theorem jacobian (x : Fin t → Vec ℂ) :
    RegularBlocks Q.grad x ↔ ∀ i j, x i = 0 → x j = 0 → i = j := by
  refine ⟨fun h i j hi hj => by_contra fun hij => ?_, regular_blocks Q.grad_complex_zero⟩
  exact singular_blocks (g := Q.grad (F := ℂ)) (by funext i; simp [grad]) hij hi hj h

theorem diagonal_regular (x : Vec ℂ) (hx : x ≠ 0) :
    RegularBlocks Q.grad (fun _ : Fin t => x) := by
  exact (Q.jacobian _).mpr fun _ _ hi _ => (hx hi).elim

end Form

end BeyondBox.SphereCaps
