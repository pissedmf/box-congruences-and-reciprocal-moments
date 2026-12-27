module

public import BeyondBox.NewPoints.Actions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Fin.VecNotation

/-!
# The six transformations preserving the nonabelian pencil
-/

@[expose] public section

noncomputable section

open Equiv
open scoped Classical

namespace BeyondBox.NewPoints.Triangle

/-- A normalized configuration of three distinct affine points.
An affine change of coordinates fixes the shape. -/
abbrev U (K : Type) [Field K] := {x : K // x ≠ 0 ∧ x ≠ -1}

variable {K : Type} [Field K]

def std (x : U K) : Fin 3 → K := ![x.val, 0, -1]

theorem std_inj (x : U K) : Function.Injective (std x) := by
  have h := x.property
  intro i j
  fin_cases i <;> fin_cases j <;> simp [std, h.1,h.2, Ne.symm h.1, Ne.symm h.2]

def shape (f : Fin 3 → K) (hf : Function.Injective f) : U K :=
  ⟨(f 0 - f 1) / (f 1 - f 2), by
    have h01 : f 0 - f 1 ≠ 0 := sub_ne_zero.mpr (hf.ne (by decide))
    have h12 : f 1 - f 2 ≠ 0 := sub_ne_zero.mpr (hf.ne (by decide))
    have h02 : f 0 ≠ f 2 := hf.ne (by decide)
    refine ⟨div_ne_zero h01 h12,fun he => h02 ?_⟩
    have hh := (div_eq_iff h12).mp he
    calc
      _ = f 0 - f 1 + f 1 := by ring
      _ = _ := by rw [hh]; ring⟩

theorem normalize (f : Fin 3 → K) (hf : Function.Injective f) (i : Fin 3) :
    std (shape f hf) i = (f i - f 1) / (f 1 - f 2) := by
  have h12 : f 1 - f 2 ≠ 0 := sub_ne_zero.mpr (hf.ne (by decide))
  fin_cases i
  · rfl
  · simp [std]
  · change -1 = (f 2-f 1)/(f 1-f 2)
    field_simp
    ring

def move (σ : Perm (Fin 3)) (x : U K) : U K :=
  shape (std x ∘ σ.symm) ((std_inj x).comp σ.symm.injective)

theorem move_one (x : U K) : move 1 x = x := by
  apply Subtype.ext
  change (x.val-0)/(0-(-1)) = x.val
  simp

theorem move_mul (σ τ : Perm (Fin 3)) (x : U K) :
    move (σ*τ) x = move σ (move τ x) := by
  let f := std x ∘ τ.symm
  have hf := (std_inj x).comp τ.symm.injective
  apply Subtype.ext
  change (f (σ.symm 0) - f (σ.symm 1)) / (f (σ.symm 1) - f (σ.symm 2)) =
    (std (shape f hf) (σ.symm 0) - std (shape f hf) (σ.symm 1)) /
    (std (shape f hf) (σ.symm 1) - std (shape f hf) (σ.symm 2))
  have h : f 1 - f 2 ≠ 0 := sub_ne_zero.mpr (hf.ne (by decide))
  simp only [normalize, ← sub_div, sub_sub_sub_cancel_right]
  rw [div_div_div_cancel_right₀ h]

def action (K : Type) [Field K] : Perm (Fin 3) →* Perm (U K) where
  toFun σ := ⟨move σ,move σ⁻¹,
    fun x => by rw [← move_mul, inv_mul_cancel, move_one],
    fun x => by rw [← move_mul, mul_inv_cancel, move_one]⟩
  map_one' := Equiv.ext move_one
  map_mul' σ τ := Equiv.ext (move_mul σ τ)

def J (x : K) := (x^2+x+1)^3 / (x^2*(x+1)^2)

theorem add_ne (x : U K) : x.val + 1 ≠ 0 :=
  fun h => x.property.2 (eq_neg_of_add_eq_zero_left h)

theorem den (x : U K) : x.val^2 * (x.val+1)^2 ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ x.property.1) (pow_ne_zero _ (add_ne x))

private lemma relabel (x : U K) (i j k : Fin 3)
    (h₁ : i ≠ j) (h₂ : i ≠ k) (h₃ : j ≠ k) :
    let z := (std x i-std x j)/(std x j-std x k)
    (z^2+z+1)^3*(x.val^2*(x.val+1)^2) = (x.val^2+x.val+1)^3*(z^2*(z+1)^2) := by
  have hx := x.property.1
  have ht := add_ne x
  have hx' : -1 - x.val ≠ 0 := sub_ne_zero.mpr x.property.2.symm
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [std] at h₁ h₂ h₃ ⊢ <;> field_simp <;> ring

theorem invariant (σ : Perm (Fin 3)) (x : U K) : J (move σ x).val = J x.val := by
  apply (div_eq_div_iff (den (move σ x)) (den x)).mpr
  exact relabel x (σ.symm 0) (σ.symm 1) (σ.symm 2)
    (σ.symm.injective.ne (by decide)) (σ.symm.injective.ne (by decide))
    (σ.symm.injective.ne (by decide))

/-- Every shape change lifts with the new ordinate determined by t. -/
theorem lift (x : U K) (t : K) :
    (t * x.val * (x.val+1))^2 = (x.val^2+x.val+1)^3 + x.val^2*(x.val+1)^2 ↔
      t^2 = 1 + J x.val := by
  unfold J
  conv_rhs => rw [← sub_eq_iff_eq_add', eq_div_iff (den x)]
  constructor <;> intro he <;> linear_combination he

theorem lifted (x : U K) (t : K) (σ : Perm (Fin 3))
    (he : (t * x.val * (x.val+1))^2 = (x.val^2+x.val+1)^3 + x.val^2*(x.val+1)^2) :
    let z := (move σ x).val
    (t * z * (z+1))^2 = (z^2+z+1)^3 + z^2*(z+1)^2 := by
  exact (lift (move σ x) t).mpr ((lift x t).mp he |>.trans (by rw [invariant]))

theorem rotation (x : U K) :
    (move (swap 1 2 * swap 0 1) x).val = -1 / (x.val + 1) := by
  change (0-(-1:K))/(-1-x.val) = _
  rw [show (-1 : K)-x.val = -(x.val+1) by ring,div_neg]
  ring

theorem reflection (x : U K) :
    (move (swap 0 2) x).val = 1 / x.val := by
  change ((-1:K)-0)/(0-x.val) = _
  rw [zero_sub]
  ring

variable [CharZero K]

private lemma trivial_shape (i j k : Fin 3) (h₁ : i ≠ j) (h₂ : i ≠ k) (h₃ : j ≠ k)
    (h : let f : Fin 3 → K := ![2,0,-1]
         (f i-f j)/(f j-f k) = 2) : i = 0 ∧ j = 1 ∧ k = 2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h₁ h₂ h₃ ⊢ <;> norm_num at h

/-- A generic shape has trivial stabilizer. Evaluating at two suffices
for faithfulness, independently of whether a given special fibre ramifies. -/
theorem faithful (K : Type) [Field K] [CharZero K] :
    Function.Injective (action K) := by
  apply (injective_iff_map_eq_one _).mpr
  intro σ hσ
  let x : U K := ⟨2, by norm_num⟩
  have h : (move σ x).val = 2 :=
    congrArg (fun ρ : Perm (U K) => (ρ x).val) hσ
  obtain ⟨h₀,h₁,h₂⟩ := trivial_shape (K := K) (σ.symm 0) (σ.symm 1) (σ.symm 2)
    (σ.symm.injective.ne (by decide)) (σ.symm.injective.ne (by decide))
    (σ.symm.injective.ne (by decide)) h
  have he : σ.symm = (1 : Perm (Fin 3)) := by
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  exact inv_eq_one.mp he

end BeyondBox.NewPoints.Triangle
