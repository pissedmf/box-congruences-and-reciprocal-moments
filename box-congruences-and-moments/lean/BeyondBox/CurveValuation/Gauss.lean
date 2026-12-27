module

public import BeyondBox.CurveValuation.Orders
public import Mathlib.RingTheory.Polynomial.GaussNorm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

noncomputable section

section

/-!
# Gauss orders with an arbitrary real radius
-/

open Polynomial Real
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F : Type} [Field F]

namespace Value

variable (D : Value F)

def magnitude (x : F) := if x = 0 then 0 else Real.exp (-D.v x)

theorem positive (x : F) : 0 ≤ D.magnitude x := by
  unfold magnitude
  split
  · exact le_rfl
  exact (Real.exp_pos _).le

theorem ultrametric (x y : F) :
    D.magnitude (x+y) ≤ max (D.magnitude x) (D.magnitude y) := by
  by_cases hx : x = 0
  · rw [hx,zero_add]; exact le_max_right _ _
  by_cases hy : y = 0
  · rw [hy,add_zero]; exact le_max_left _ _
  by_cases hs : x + y = 0
  · rw [hs,show D.magnitude 0 = 0 by simp [magnitude]]
    exact (D.positive _).trans (le_max_left _ _)
  simp only [magnitude,ite_eq_right hx,ite_eq_right hy,ite_eq_right hs,le_max_iff,Real.exp_le_exp,neg_le_neg_iff]
  exact min_le_iff.mp (D.add hx hy hs)

def absolute : AbsoluteValue F ℝ where
  toFun := D.magnitude
  map_mul' := by
    intro x y
    by_cases hx : x = 0
    · simp [hx,magnitude]
    by_cases hy : y = 0
    · simp [hy,magnitude]
    simp only [magnitude,ite_eq_right hx,ite_eq_right hy,ite_eq_right (mul_ne_zero hx hy),
      D.mul hx hy,neg_add,Real.exp_add]
  nonneg' := D.positive
  eq_zero' := by
    intro x
    simp [magnitude,Real.exp_ne_zero]
  add_le' x y := (D.ultrametric x y).trans (max_le
    (le_add_of_nonneg_right (D.positive y)) (le_add_of_nonneg_left (D.positive x)))

theorem nonarch : IsNonarchimedean D.absolute := D.ultrametric

theorem abs_eq {x : F} (hx : x ≠ 0) : D.absolute x = Real.exp (-D.v x) := ite_eq_right hx

end Value

structure Poly (D : Value F) where
  v : F[X] → ℝ
  constant : ∀ a : F, v (C a) = D.v a
  mul : ∀ {p q}, p ≠ 0 → q ≠ 0 → v (p*q) = v p + v q
  add : ∀ {p q}, p ≠ 0 → q ≠ 0 → p+q ≠ 0 → min (v p) (v q) ≤ v (p+q)

namespace Value

variable (D : Value F) (r : ℝ)

def norm (p : F[X]) := p.gaussNorm D.absolute (Real.exp (-r))

theorem norm_pos {p : F[X]} (hp : p ≠ 0) : 0 < D.norm r p := by
  exact lt_of_le_of_ne (p.gaussNorm_nonneg D.absolute (Real.exp_pos _).le)
    (Ne.symm ((p.gaussNorm_eq_zero_iff D.absolute
      (fun _ h => (D.absolute.eq_zero).mp h) (Real.exp_pos _)).not.mpr hp))

def gauss : Poly D where
  v p := -Real.log (D.norm r p)
  constant := by
    intro a
    rw [norm,gaussNorm_C]
    by_cases h : a = 0
    · rw [h,map_zero,Real.log_zero,neg_zero,D.zero]
    rw [D.abs_eq h,Real.log_exp,neg_neg]
  mul := by
    intro p q hp hq
    have he : D.norm r (p*q) = D.norm r p * D.norm r q :=
      gaussNorm_mul D.nonarch (Real.exp_pos _) _ _
    rw [he,Real.log_mul (D.norm_pos r hp).ne' (D.norm_pos r hq).ne',neg_add]
  add := by
    intro p q _ _ hs
    have he : D.norm r (p+q) ≤ max (D.norm r p) (D.norm r q) :=
      isNonarchimedean_gaussNorm D.absolute D.nonarch (Real.exp_pos _).le p q
    rw [min_le_iff,neg_le_neg_iff,neg_le_neg_iff]
    exact (le_max_iff.mp he).imp (Real.log_le_log (D.norm_pos r hs))
      (Real.log_le_log (D.norm_pos r hs))

theorem term (p : F[X]) (n : ℕ) (hn : p.coeff n ≠ 0) :
    D.absolute (p.coeff n) * Real.exp (-r)^n = Real.exp (-(D.v (p.coeff n) + n*r)) := by
  rw [D.abs_eq hn,neg_add,Real.exp_add,← mul_neg,Real.exp_natCast_mul]

theorem upper {p : F[X]} (i : ℕ) (hi : p.coeff i ≠ 0) :
    (D.gauss r).v p ≤ D.v (p.coeff i) + i*r := by
  have h := p.le_gaussNorm D.absolute (Real.exp_pos (-r)).le i
  rw [D.term _ _ _ hi] at h
  have ht := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at ht
  exact neg_le.mp ht

theorem selected {p : F[X]} (hp : p ≠ 0) :
    ∃ i, p.coeff i ≠ 0 ∧ (D.gauss r).v p = D.v (p.coeff i) + i*r := by
  obtain ⟨i,hi⟩ := p.exists_eq_gaussNorm D.absolute (Real.exp (-r))
  have hn : p.coeff i ≠ 0 := by
    intro h
    rw [h,map_zero,zero_mul] at hi
    exact (D.norm_pos r hp).ne' hi
  refine ⟨i,hn,?_⟩
  change -Real.log (p.gaussNorm D.absolute (Real.exp (-r))) = _
  rw [hi,D.term _ _ _ hn,Real.log_exp,neg_neg]

end Value

end BeyondBox.CurveValuation

end

section

/-!
# Linear factors under translation and estimates from coefficients
-/

open Polynomial Finset
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F : Type} [Field F] {D : Value F}

namespace Poly

variable (P : Poly D) {p q : F[X]} {r s : ℝ}

def high (p : F[X]) (r : ℝ) := p ≠ 0 → r ≤ P.v p

theorem plus (h : P.high p r) (g : P.high q r) : P.high (p+q) r := by
  by_cases hp : p = 0
  · rwa [hp,zero_add]
  by_cases hq : q = 0
  · rwa [hq,add_zero]
  exact fun hs => (le_min (h hp) (g hq)).trans (P.add hp hq hs)

theorem sum {ι : Type} (s : Finset ι) (f : ι → F[X]) (h : ∀ i ∈ s, P.high (f i) r) :
    P.high (∑ i ∈ s, f i) r := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact fun h => (h rfl).elim
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact P.plus (h _ (mem_insert_self _ _)) (ih fun _ hj => h _ (mem_insert_of_mem hj))

theorem pow (hp : p ≠ 0) (n : ℕ) : P.v (p^n) = n * P.v p := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul,← map_one (C : F →+* F[X]),P.constant,D.one]
  | succ n ih => rw [pow_succ,P.mul (pow_ne_zero _ hp) hp,ih,Nat.cast_succ,add_mul,one_mul]

theorem bound (h : ∀ n, p.coeff n ≠ 0 → r ≤ D.v (p.coeff n) + n * P.v X) :
    P.high p r := by
  rw [p.as_sum_range_C_mul_X_pow]
  refine P.sum _ _ (fun i _ hn => ?_)
  obtain ⟨hc,ht⟩ := mul_ne_zero_iff.mp hn
  rw [P.mul hc ht,P.constant,P.pow X_ne_zero]
  exact h _ (C_ne_zero.mp hc)

theorem lower (h : ∀ n, D.high (p.coeff n) r) (hp : p ≠ 0) :
    r - p.natDegree * max 0 (-P.v X) ≤ P.v p := by
  refine P.bound ?_ hp
  intro i hi
  have ht : (i:ℝ) ≤ p.natDegree := by exact_mod_cast le_natDegree_of_ne_zero hi
  have he := mul_le_mul_of_nonneg_right ht (le_max_left 0 (-P.v X))
  have hx := mul_le_mul_of_nonneg_left (le_max_right 0 (-P.v X)) (Nat.cast_nonneg i)
  linarith [h i hi]

def translate (a : F) : Poly D where
  v p := P.v (taylor a p)
  constant x := by rw [taylor_C,P.constant]
  mul h g := by rw [taylor_mul,P.mul ((taylor_eq_zero a _).not.mpr h) ((taylor_eq_zero a _).not.mpr g)]
  add := by
    intro p q h g e
    have he := (taylor_eq_zero a _).not.mpr e
    rw [map_add] at he ⊢
    exact P.add ((taylor_eq_zero a _).not.mpr h) ((taylor_eq_zero a _).not.mpr g) he

end Poly

namespace Value

variable (D : Value F) (r : ℝ)

theorem variable_value : (D.gauss r).v X = r := by
  obtain ⟨i,h,he⟩ := D.selected r (X_ne_zero (R := F))
  rw [coeff_X] at h he
  have hi : i = 1 := by
    by_contra hne
    simp [hne] at h
  subst i
  simpa [D.one] using he

theorem linear (a : F) :
    (D.gauss r).v (X + C a) = if a = 0 then r else min r (D.v a) := by
  by_cases h : a = 0
  · rw [ite_eq_left h,h,map_zero,add_zero,D.variable_value]
  rw [ite_eq_right h]
  have hn : (X + C a : F[X]) ≠ 0 := by
    intro hz
    have he := congrArg (fun p : F[X] => p.coeff 1) hz
    simp at he
  have h₁ := D.upper r (p := X+C a) 1 (by simp)
  have h₀ := D.upper r (p := X+C a) 0 (by simpa using h)
  simp [D.one] at h₁ h₀
  refine le_antisymm (le_min h₁ h₀) ?_
  simpa only [D.variable_value,(D.gauss r).constant] using
    (D.gauss r).add X_ne_zero (C_ne_zero.mpr h) hn

theorem translated (a b : F) :
    ((D.gauss r).translate a).v (X - C b) =
      if a = b then r else min r (D.v (a-b)) := by
  change (D.gauss r).v (taylor a (X-C b)) = _
  rw [map_sub,taylor_X,taylor_C,add_sub_assoc,← map_sub,D.linear,sub_eq_zero]

end Value

end BeyondBox.CurveValuation

end
