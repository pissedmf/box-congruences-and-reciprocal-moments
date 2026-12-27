module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp

/-!
# Finite means and the variance of pairwise independent summands
-/

@[expose] public section

noncomputable section

section

open Finset
open scoped Classical

namespace BeyondBox.MomentGeometry.Selection

variable {X Y : Type*} [Fintype X] [Fintype Y]

def avg (f : X → ℝ) := (Fintype.card X : ℝ)⁻¹ * ∑ x, f x

theorem avg_const [Nonempty X] (c : ℝ) : avg (fun _ : X => c) = c := by
  have hn := Fintype.card_pos (α := X)
  rw [avg,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

theorem avg_add (f g : X → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg,sum_add_distrib,mul_add]

theorem avg_sub (f g : X → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg,sum_sub_distrib,mul_sub]

theorem avg_left (a : ℝ) (g : X → ℝ) :
    avg (fun x => a * g x) = a * avg g := by
  simp only [avg,← mul_sum]
  ring

theorem avg_right (a : ℝ) (g : X → ℝ) :
    avg (fun x => g x * a) = avg g * a := by
  simp only [avg,← sum_mul,mul_assoc]

theorem avg_sum (g : X → Y → ℝ) :
    avg (fun x => ∑ y, g x y) = ∑ y, avg (fun x => g x y) := by
  unfold avg
  rw [sum_comm,mul_sum]

theorem avg_le {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)

theorem obtain_lt [Nonempty X] {g : X → ℝ} {c : ℝ} (h : avg g < c) : ∃ x, g x < c := by
  by_contra! hh
  exact h.not_ge ((avg_const (X := X) c).symm.le.trans (avg_le hh))

theorem avg_swap (g : X → Y → ℝ) :
    avg (fun x => avg (g x)) = avg (fun y => avg (fun x => g x y)) := by
  unfold avg
  simp only [← mul_sum]
  rw [sum_comm]
  ring

theorem avg_prod (f : X → ℝ) (g : Y → ℝ) :
    avg (fun xy : X × Y => f xy.1 * g xy.2) = avg f * avg g := by
  simp only [avg,Fintype.sum_prod_type,← mul_sum,← sum_mul,Fintype.card_prod,Nat.cast_mul,
    mul_inv_rev]
  ring

theorem avg_translation [AddCommGroup X] (a : X) (g : X → ℝ) :
    avg (fun x => g (x+a)) = avg g := by
  unfold avg
  exact congrArg ((Fintype.card X:ℝ)⁻¹ * ·) (Equiv.sum_comp (Equiv.addRight a) g)

theorem avg_image [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (hf : Function.Surjective f) (g : Y → ℝ) :
    avg (fun x => g (f x)) = avg g := by
  have hi (y) : avg (fun x => g (f x + y)) = avg (fun x => g (f x)) := by
    obtain ⟨a,rfl⟩ := hf y
    simpa only [map_add] using avg_translation a (fun x => g (f x))
  have he := avg_swap (fun x y => g (f x + y))
  simp_rw [hi] at he
  simp_rw [show ∀ x, avg (fun y => g (f x + y)) = avg g by
    intro x; simp_rw [add_comm (f x)]; exact avg_translation _ g] at he
  rw [avg_const,avg_const] at he
  exact he.symm

theorem variance [Nonempty X] (g : X → ℝ) :
    avg (fun x => (g x - avg g)^2) ≤ avg (fun x => g x ^ 2) := by
  simp only [sub_sq,avg_add,avg_sub,avg_const,avg_right,avg_left]
  nlinarith [sq_nonneg (avg g)]

/-- The cross terms vanish without joint independence. -/
theorem variance_sum {T : X → Y → ℝ}
    (h : ∀ i j, i ≠ j → avg (fun x => T x i * T x j) = 0) :
    avg (fun x => (∑ i, T x i)^2) = ∑ i, avg (fun x => (T x i)^2) := by
  simp only [sq,sum_mul,mul_sum,avg_sum]
  exact sum_congr rfl fun i _ =>
    sum_eq_single_of_mem i (mem_univ _) fun j _ hj => h j i hj

end BeyondBox.MomentGeometry.Selection

end

/-!
## Pairwise independent residues at separated sites
-/

section

open Finset
open scoped Classical

namespace BeyondBox.MomentGeometry.Selection

variable {κ X : Type} [Fintype κ] {ℓ : ℕ} [Fact ℓ.Prime]

abbrev Form (κ : Type) (ℓ : ℕ) := ZMod ℓ × (κ → ZMod ℓ)

def affine (x : κ → ZMod ℓ) : Form κ ℓ →+ ZMod ℓ where
  toFun a := a.1 + ∑ i, a.2 i * x i
  map_zero' := by simp
  map_add' := by
    intro a b
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,sum_add_distrib]
    ring

theorem uniform (x : κ → ZMod ℓ) : Function.Surjective (affine x) :=
  fun u => ⟨(u,0),by simp [affine]⟩

theorem joint {x y : κ → ZMod ℓ} (h : x ≠ y) :
    Function.Surjective ((affine x).prod (affine y)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rintro ⟨u,v⟩
  let t := (u-v)/(x i-y i)
  have hz := sub_ne_zero.mpr hi
  have he : t*(x i-y i) = u-v := div_mul_cancel₀ _ hz
  let a : Form κ ℓ := (u - t*x i,fun j => if j = i then t else 0)
  have eval (w : κ → ZMod ℓ) : affine w a = u - t*x i + t*w i := by
    simp [affine,a,ite_mul]
  refine ⟨a,Prod.ext ?_ ?_⟩
  · change affine x a = u
    rw [eval,sub_add_cancel]
  change affine y a = v
  rw [eval]
  linear_combination -he

theorem residual (g : ZMod ℓ → ℝ) {x y : κ → ZMod ℓ} (h : x ≠ y) :
    avg (fun a => (g (affine x a) - avg g) * (g (affine y a) - avg g)) = 0 := by
  let g' := fun u => g u - avg g
  have hz : avg g' = 0 := by unfold g'; rw [avg_sub,avg_const,sub_self]
  exact (avg_image _ (joint h) (fun p => g' p.1 * g' p.2)).trans
    ((avg_prod g' g').trans (by rw [hz,zero_mul]))

theorem weighted [Fintype X] (s : X → κ → ZMod ℓ) (hs : Function.Injective s)
    (b : X → ℝ) (g : ZMod ℓ → ℝ) :
    avg (fun a => (∑ x, b x * (g (affine (s x) a) - avg g)) ^ 2) ≤
      (∑ x, b x ^ 2) * avg (fun u => g u ^ 2) := by
  rw [variance_sum, sum_mul]
  · refine sum_le_sum fun x _ => ?_
    simp only [mul_pow,avg_left]
    rw [avg_image (affine (s x)) (uniform (s x)) (fun u => (g u - avg g)^2)]
    exact mul_le_mul_of_nonneg_left (variance g) (sq_nonneg _)
  intro x y h
  simp only [mul_mul_mul_comm (b x) _ (b y),avg_left,residual g (hs.ne h),mul_zero]

end BeyondBox.MomentGeometry.Selection

end
