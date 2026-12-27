module

public import BeyondBox.MovingSupports.Interface
public import BeyondBox.MovingSupports.Draws
public import Mathlib.Tactic.LinearCombination
public import BeyondBox.MovingSupports.Moment

/-!
# Pairwise independent affine equations and tangent conditions
-/

@[expose] public section


noncomputable section

open Finset
open scoped Classical BigOperators

namespace BeyondBox.MovingSupports

variable {A B : Type} [Fintype A] [Fintype B] [AddGroup A] [AddGroup B]

/-- A surjective additive map sends uniform inputs to uniform outputs. -/
theorem uniform_zero (f : A →+ B) (hf : Function.Surjective f) :
    (𝔼 x, bit (f x = 0)) = 1 / Fintype.card B := by
  have h (y : B) : (𝔼 x, bit (f x = y)) = 𝔼 x, bit (f x = 0) := by
    obtain ⟨u,rfl⟩ := hf y
    refine Fintype.expect_equiv (Equiv.subRight u) _ _ fun x ↦ ?_
    simp [map_sub, sub_eq_zero]
  have hs : ∑ _y : B, (𝔼 x, bit (f x = 0)) = (1 : ℝ) := by
    calc
      _ = ∑ y : B, (𝔼 x, bit (f x = y)) := sum_congr rfl fun y _ ↦ (h y).symm
      _ = 𝔼 x, ∑ y : B, bit (f x = y) := (expect_sum_comm _ _ _).symm
      _ = _ := by simp [bit]
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans hs)

variable {N p : ℕ}

/-- Evaluation of the directional derivative and of the affine equation. -/
def slope (v : Fin N → ZMod p) : Coeff N p →+ ZMod p where
  toFun w := ∑ j, v j * w j.succ
  map_zero' := by simp
  map_add' := by intros; simp [mul_add,sum_add_distrib]

def value (x : Fin N → ZMod p) : Coeff N p →+ ZMod p where
  toFun w := w 0 + slope x w
  map_zero' := by simp
  map_add' := by intros; simp [add_add_add_comm]

def simple (i : Fin N) (a t : ZMod p) : Coeff N p :=
  Fin.cons a (fun j ↦ if i = j then t else 0)

@[simp] theorem slope_simple (x : Fin N → ZMod p) (i : Fin N) (a t : ZMod p) :
    slope x (simple i a t) = x i * t := by
  simp [slope,simple,mul_ite]

@[simp] theorem value_simple (x : Fin N → ZMod p) (i : Fin N) (a t : ZMod p) :
    value x (simple i a t) = a + x i * t := by
  change (simple i a t) 0 + _ = _
  rw [slope_simple]
  simp [simple]

theorem value_surj (x : Fin N → ZMod p) : Function.Surjective (value x) := by
  intro a
  exact ⟨Fin.cons a 0,by simp [value,slope]⟩

variable [Fact p.Prime]

theorem two_values {x y : Fin N → ZMod p} (h : x ≠ y) :
    Function.Surjective ((value x).prod (value y)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rintro ⟨a,b⟩
  let t := (b-a)/(y i-x i)
  have ht : (y i-x i)*t = b-a := mul_div_cancel₀ _ (sub_ne_zero.mpr hi.symm)
  refine ⟨simple i (a - x i*t) t, Prod.ext ?_ ?_⟩
  · simp
  change value y _ = b
  rw [value_simple]
  linear_combination ht

theorem tangent_surj (x : Fin N → ZMod p) {v : Fin N → ZMod p} (h : v ≠ 0) :
    Function.Surjective ((value x).prod (slope v)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rintro ⟨a,b⟩
  let t := b / v i
  refine ⟨simple i (a - x i*t) t, Prod.ext ?_ ?_⟩
  · simp
  change slope v _ = b
  rw [slope_simple]
  exact mul_div_cancel₀ _ hi

end BeyondBox.MovingSupports

end

/-!
## Covariance and failed tangencies of a uniform affine equation
-/


noncomputable section

open Finset
open scoped Classical BigOperators

namespace BeyondBox.MovingSupports

variable {A : Type} {N p : ℕ} [Fact p.Prime]

def onPlane (r : A → Fin N → ZMod p) (w : Coeff N p) (x : A) :=
  value (r x) w = 0

def crosses (v : A → Fin N → ZMod p) (w : Coeff N p) (x : A) :=
  slope (v x) w ≠ 0

theorem plane_mass (r : A → Fin N → ZMod p) (x : A) :
    (𝔼 w, bit (onPlane r w x)) = 1 / (p : ℝ) := by
  simpa [onPlane,ZMod.card] using uniform_zero _ (value_surj (r x))

theorem plane_joint (r : A → Fin N → ZMod p) {x y : A} (h : r x ≠ r y) :
    (𝔼 w, bit (onPlane r w x) * bit (onPlane r w y)) = (1 / (p : ℝ))^2 := by
  have he (w : Coeff N p) : bit (onPlane r w x) * bit (onPlane r w y) =
      bit (((value (r x)).prod (value (r y))) w = 0) := by
    by_cases hx : value (r x) w = 0 <;> by_cases hy : value (r y) w = 0 <;>
      simp [bit,onPlane,Prod.ext_iff,hx,hy]
  simp_rw [he]
  rw [uniform_zero _ (two_values h), Fintype.card_prod, ZMod.card,Nat.cast_mul,one_div,
    one_div,sq,mul_inv]

theorem plane_loss (r v : A → Fin N → ZMod p) {x : A} (hv : v x ≠ 0) :
    (𝔼 w, bit (onPlane r w x ∧ ¬ crosses v w x)) = (1 / (p : ℝ))^2 := by
  have he (w : Coeff N p) : (onPlane r w x ∧ ¬ crosses v w x) ↔
      (((value (r x)).prod (slope (v x))) w = 0) := by
    simp [onPlane,crosses,Prod.ext_iff]
  simp_rw [he]
  rw [uniform_zero _ (tangent_surj _ hv), Fintype.card_prod,ZMod.card,Nat.cast_mul,
    one_div,one_div,sq,mul_inv]

theorem plane_covariance (r : A → Fin N → ZMod p) (x y : A) :
    let d := 1 / (p : ℝ)
    (𝔼 w, centered (onPlane r) d x w * centered (onPlane r) d y w) =
      (𝔼 w, bit (onPlane r w x) * bit (onPlane r w y)) - d^2 := by
  intro d
  simp_rw [centered,sub_mul,mul_sub,expect_sub_distrib,← expect_mul,← mul_expect]
  rw [plane_mass,plane_mass,Fintype.expect_const]
  unfold d
  ring

theorem plane_indep (r : A → Fin N → ZMod p) (x y : A) (h : ¬ r x = r y) :
    (𝔼 w, centered (onPlane r) (1/p) x w * centered (onPlane r) (1/p) y w) = 0 := by
  rw [plane_covariance,plane_joint r h,sub_self]

theorem plane_equal (r : A → Fin N → ZMod p) (x y : A) (_ : r x = r y) :
    (𝔼 w, centered (onPlane r) (1/p) x w * centered (onPlane r) (1/p) y w) ≤ 1/p := by
  rw [plane_covariance]
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  rw [← plane_mass r x]
  exact expect_le_expect fun _ _ ↦ mul_le_of_le_one_right (bit_nn _) (bit_le _)

end BeyondBox.MovingSupports

end
