module

public import BeyondBox.SphereRestriction.ComplexForm

/-!
# Exact analytic Taylor matrices for polynomial families
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open MvPolynomial

abbrev Bil := Fin 3 → Fin 3 → ℂ
abbrev CPoly := MvPolynomial (Fin 3) ℂ

def lin (g u : CPt) : ℂ := ∑ i, g i * u i

def bil (A : Bil) (u v : CPt) : ℂ := ∑ i, ∑ j, A i j * u i * v j

def gradP (p : CPoly) (x : CPt) : CPt := fun i => eval x (pderiv i p)

lemma lin_add (f g x : CPt) : lin (f+g) x = lin f x + lin g x := by
  simp [lin, add_mul, sum_add_distrib]

lemma lin_smul (r : ℂ) (f x : CPt) : lin (r • f) x = r * lin f x := by
  simp [lin, Finset.mul_sum, mul_assoc]

lemma bil_add (A B : Bil) (u v : CPt) : bil (A+B) u v = bil A u v + bil B u v := by
  simp [bil, add_mul, sum_add_distrib]

lemma bil_smul (r : ℂ) (A : Bil) (u v : CPt) : bil (r • A) u v = r * bil A u v := by
  simp [bil, Finset.mul_sum, mul_assoc]

private def column (g : CPt) (k : Fin 3) : Bil := fun i j => if k = j then g i else 0

private lemma bil_column (g u v : CPt) (k : Fin 3) :
    bil (column g k) u v = lin g u * v k := by
  simp [bil, column, ite_mul, lin, sum_mul]

private lemma lin_grad_mul_X (p : CPoly) (x v : CPt) (k : Fin 3) :
    lin (gradP (p * X k) x) v = x k * lin (gradP p x) v + eval x p * v k := by
  have he : gradP (p * X k) x = x k • gradP p x + fun i => if k = i then eval x p else 0 := by
    ext i
    by_cases h : k = i
    · subst i; simp [gradP, add_comm]
    · simp [gradP, pderiv_X_of_ne h, h]
  rw [he, lin_add, lin_smul]
  simp [lin, ite_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {z : E} {x y : E → CPt} {p q : E → CPoly}

/-- An exact second-order expansion from the moving centre `x` to `y`.
Only the symmetric part of the remainder matrix at the base point matters. -/
def TaylorMatrix (z : E) (x y : E → CPt) (p : E → CPoly) : Prop :=
  ∃ H : E → Bil, (∀ i j, AnalyticAt ℂ (fun t => H t i j) z) ∧
    (∀ t, eval (y t) (p t) = eval (x t) (p t) +
      lin (gradP (p t) (x t)) (y t - x t) + bil (H t) (y t - x t) (y t - x t)) ∧
    ∀ i j, H z i j + H z j i = eval (x z) (pderiv i (pderiv j (p z)))

namespace TaylorMatrix

lemma const (a : ℂ) : TaylorMatrix z x y (fun _ => C a) := by
  refine ⟨fun _ => 0, fun _ _ => analyticAt_const, fun t => ?_, fun _ _ => ?_⟩
  · simp [lin, gradP, bil]
  · simp

lemma add (hp : TaylorMatrix z x y p) (hq : TaylorMatrix z x y q) :
    TaylorMatrix z x y (fun t => p t + q t) := by
  obtain ⟨H, hh, he, hd⟩ := hp
  obtain ⟨J, hj, hf, hg⟩ := hq
  refine ⟨fun t => H t + J t, fun i j => (hh i j).add (hj i j), ?_, ?_⟩
  · intro t
    have h : gradP (p t + q t) (x t) = gradP (p t) (x t) + gradP (q t) (x t) := by
      ext i; simp [gradP]
    rw [map_add, he, hf, map_add, h, lin_add, bil_add]
    ring
  · intro i j
    simp only [Pi.add_apply, map_add, ← hd, ← hg]
    ring

lemma scalar (hp : TaylorMatrix z x y p) {r : E → ℂ} (hr : AnalyticAt ℂ r z) :
    TaylorMatrix z x y (fun t => C (r t) * p t) := by
  obtain ⟨H, hh, he, hd⟩ := hp
  refine ⟨fun t => r t • H t, fun i j => hr.mul (hh i j), ?_, ?_⟩
  · intro t
    have h : gradP (C (r t) * p t) (x t) = r t • gradP (p t) (x t) := by
      ext i; simp [gradP]
    rw [map_mul, he, map_mul, eval_C, eval_C, h, lin_smul, bil_smul]
    ring
  · intro i j
    simp only [Pi.smul_apply, smul_eq_mul, pderiv_C_mul, map_mul, eval_C, ← hd]
    ring

lemma mul_X (hp : TaylorMatrix z x y p) (heq : y z = x z) (k : Fin 3) (hy : AnalyticAt ℂ (fun t => y t k) z)
    (hg : ∀ i, AnalyticAt ℂ (fun t => gradP (p t) (x t) i) z) :
    TaylorMatrix z x y (fun t => p t * X k) := by
  obtain ⟨H, hh, he, hd⟩ := hp
  refine ⟨fun t => y t k • H t + column (gradP (p t) (x t)) k, ?_, ?_, ?_⟩
  · intro i j
    simp only [column, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : k = j
    · simp only [ite_eq_left h]
      exact (hy.mul (hh i j)).add (hg i)
    · simp only [ite_eq_right h, add_zero]
      exact hy.mul (hh i j)
  · intro t
    rw [map_mul, he, eval_X, map_mul, eval_X, lin_grad_mul_X, bil_add, bil_smul, bil_column,
      Pi.sub_apply]
    ring
  · intro i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, column, gradP, pderiv_mul, map_add,
      pderiv_X, Pi.single_apply, heq]
    split_ifs <;> simp [← hd i j] <;> ring

lemma fixed (hx : ∀ i, AnalyticAt ℂ (fun t => x t i) z)
    (hy : ∀ i, AnalyticAt ℂ (fun t => y t i) z) (heq : y z = x z) (f : CPoly) :
    TaylorMatrix z x y (fun _ => f) := by
  induction f using MvPolynomial.induction_on with
  | C a => exact const a
  | add p q hp hq => exact hp.add hq
  | mul_X p k hp =>
    exact hp.mul_X heq k (hy k) (fun i => analytic_eval hx (pderiv i p))

theorem family {b : ℕ} {w : E → CPar b}
    (hx : ∀ i, AnalyticAt ℂ (fun t => x t i) z)
    (hy : ∀ i, AnalyticAt ℂ (fun t => y t i) z)
    (hw : ∀ i, AnalyticAt ℂ (fun t => w t i) z) (heq : y z = x z) :
    TaylorMatrix z x y (fun t => complexForm (w t)) := by
  unfold complexForm
  generalize (Finset.univ : Finset (Fin (coeffDim b))) = S
  induction S using Finset.induction_on with
  | empty => simpa using (const (z := z) (x := x) (y := y) 0)
  | @insert i S hi ih =>
    simp_rw [sum_insert hi]
    exact ((fixed hx hy heq _).scalar (hw i)).add ih

end TaylorMatrix

end BeyondBox.SphereRestriction
