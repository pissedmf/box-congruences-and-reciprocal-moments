module

public import BeyondBox.BranchFactors.Orders
public import BeyondBox.BranchFactors.Area
public import BeyondBox.BranchFactors.Places
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Positivity and convergence of the specialization constant
-/

@[expose] public section

noncomputable section

section

open Finset Real Filter MeasureTheory
open scoped Classical

namespace BeyondBox.BranchFactors

open scoped ENNReal
variable {ι : Type*} [Fintype ι] {m B : ℕ}

namespace BranchData

/-- The archimedean polynomial and its dehomogenizations on the two slope charts. -/
structure Archimedean (A : BranchData ι m B) where
  delta : ℝ × ℝ → ℝ
  continuous : Continuous delta
  nonzero : ∃ z, delta z ≠ 0
  homogeneous : Homogeneous delta B
  left : ι → Polynomial ℝ
  right : ι → Polynomial ℝ
  left_simple : Separated left
  right_simple : Separated right
  left_eq : (fun t => delta (1,t)) = profile left (fun i => (A.cycle i).index)
  right_eq : (fun t => delta (t,1)) = profile right (fun i => (A.cycle i).index)

variable {A : BranchData ι m B}

theorem Archimedean.area (D : A.Archimedean) :
    0 < volume (region D.delta) ∧ volume (region D.delta) < ∞ ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      volume (outside D.delta L) ≤ ENNReal.ofReal (C * L ^ (2-(B:ℝ)/A.maxIndex)) := by
  refine real_factor A.maxIndex_bounds.1 A.maxIndex_bounds.2 D.homogeneous
    D.continuous D.nonzero ?_ ?_
  · rw [D.left_eq]
    exact A.order_bound D.left_simple
  · rw [D.right_eq]
    exact A.order_bound D.right_simple

include A in
theorem theta_lt_one : 2 / (B:ℝ) * m < 1 := by
  have hh := A.hyperbolic
  have hp : 0 < (B:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_mul_eq_mul_div,div_lt_one hp]
  exact_mod_cast hh

/-- The mass has the unconditioned primitive normalization. Dividing by two
chooses one signed representative. The additional denominator g is the
number of distinct base transformations, set to one for parameters. -/
theorem positive_constant (D : A.Archimedean) (P : ∀ p : Nat.Primes, Place p m)
    (roots : Nat.Primes → ι → ℕ)
    (good : ∀ᶠ p : Nat.Primes in cofinite,
      (P p).Regular (2/B) A.cycle (roots p) ∧ ∑ i, roots p i ≤ A.r)
    {g : ℕ} (hg : 0 < g) :
    Summable (fun p => |(P p).factor (2/B) - 1|) ∧
    Multipliable (fun p => (P p).factor (2/B)) ∧
    0 < volume.real (region D.delta) / (2*g) * ∏' p, (P p).factor (2/B) := by
  obtain ⟨hs,hm,hp⟩ := Place.product P (by positivity) A.theta_lt_one A.cycle roots A.r good
  obtain ⟨hl,hu,_⟩ := D.area
  have hv : 0 < volume.real (region D.delta) := ENNReal.toReal_pos hl.ne' hu.ne
  exact ⟨hs,hm,mul_pos (div_pos hv (by positivity)) hp⟩

end BranchData

end BeyondBox.BranchFactors

end

/-!
## Producing the real factor from homogeneous binary branch forms
-/

section

open Finset Real
open scoped Classical

namespace BeyondBox.BranchFactors

variable {ι : Type*} [Fintype ι] {m B : ℕ}

abbrev BinaryForm := MvPolynomial Bool ℝ

namespace BinaryForm

def atVector (P : BinaryForm) (x : ℝ × ℝ) :=
  MvPolynomial.eval (fun i : Bool => if i then x.2 else x.1) P

def chart (v : Bool) (P : BinaryForm) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C (fun i : Bool => if i = v then 1 else Polynomial.X) P

theorem chart_eval (P : BinaryForm) (v : Bool) (x : ℝ) :
    (chart v P).eval x = atVector P (if v then (x,1) else (1,x)) := by
  change Polynomial.evalRingHom x (chart v P) = _
  rw [chart,MvPolynomial.eval₂_comp_left]
  have he : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id ℝ := by
    ext
    simp
  have h : (Polynomial.evalRingHom x) ∘
      (fun i : Bool => if i = v then (1:Polynomial ℝ) else Polynomial.X) =
      fun i : Bool => if i then (if v then 1 else x) else (if v then x else 1) := by
    funext i
    cases i <;> cases v <;> simp
  rw [he,h]
  cases v <;> rfl

theorem continuous (P : BinaryForm) : Continuous P.atVector := by
  apply P.continuous_eval.comp
  apply continuous_pi
  intro i
  cases i
  · exact continuous_fst
  · exact continuous_snd

theorem homogeneous {P : BinaryForm} (h : P.IsHomogeneous B) :
    Homogeneous P.atVector B := by
  intro r x y
  have he : (fun i : Bool => if i then r*y else r*x) =
      r • (fun i : Bool => if i then y else x) := by
    funext i
    cases i <;> rfl
  change MvPolynomial.eval (fun i : Bool => if i then r*y else r*x) P = _
  rw [he,h.eval_smul]
  rfl

/-- A genuine binary form bound, uniform for all vectors inside the box. -/
theorem growth {P : BinaryForm} (h : P.IsHomogeneous B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y H : ℝ, 0 < H → |x| ≤ H → |y| ≤ H →
       |P.atVector (x,y)| ≤ C * H^B := by
  have hc := isCompact_Icc (a := (-1:ℝ)) (b := 1)
  obtain ⟨C,hC⟩ := (hc.prod hc).exists_bound_of_continuousOn P.continuous.continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  intro x y H hH hx hy
  have hs : ∀ a : ℝ, |a| ≤ H → a/H ∈ Set.Icc (-1:ℝ) 1 := fun a ha =>
    abs_le.mp (by rw [abs_div,abs_of_pos hH]; exact (div_le_one hH).mpr ha)
  have hu := hC (x/H,y/H) ⟨hs x hx,hs y hy⟩
  have he := homogeneous h H (x/H) (y/H)
  rw [mul_div_cancel₀ _ hH.ne',mul_div_cancel₀ _ hH.ne'] at he
  rw [he,abs_mul,abs_pow,abs_of_pos hH,mul_comm]
  rw [Real.norm_eq_abs] at hu
  exact mul_le_mul_of_nonneg_right
    (hu.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))) (by positivity)

end BinaryForm

namespace BranchData

variable (A : BranchData ι m B) (P : ι → BinaryForm)

def weighted := ∏ i, P i ^ (A.cycle i).index

theorem weighted_homogeneous (h : ∀ i, (P i).IsHomogeneous (A.degree i)) :
    (A.weighted P).IsHomogeneous B := by
  have hh := MvPolynomial.IsHomogeneous.prod univ
    (fun i => P i ^ (A.cycle i).index) (fun i => A.degree i * (A.cycle i).index)
    (fun i _ => (h i).pow _)
  rw [A.riemannHurwitz] at hh
  exact hh

theorem weighted_eval (v : Bool) (t : ℝ) :
    (A.weighted P).atVector (if v then (t,1) else (1,t)) =
      profile (fun i => BinaryForm.chart v (P i)) (fun i => (A.cycle i).index) t := by
  simp only [profile,BinaryForm.chart_eval,BinaryForm.atVector,weighted,map_prod,map_pow]

def archimedeanOfForms (h : ∀ i, (P i).IsHomogeneous (A.degree i))
    (hs : ∀ v, Separated (fun i => BinaryForm.chart v (P i))) : A.Archimedean where
  delta := (A.weighted P).atVector
  continuous := (A.weighted P).continuous
  homogeneous := BinaryForm.homogeneous (A.weighted_homogeneous P h)
  left := fun i => BinaryForm.chart false (P i)
  right := fun i => BinaryForm.chart true (P i)
  left_simple := hs false
  right_simple := hs true
  left_eq := funext (A.weighted_eval P false)
  right_eq := funext (A.weighted_eval P true)
  nonzero := by
    let Q := fun i => BinaryForm.chart false (P i)
    have hn : ∀ i, Q i ≠ 0 := by
      intro i he
      have ht : (Q i).eval 0 = 0 → (Q i).derivative.eval 0 ≠ 0 := (hs false).simple i 0
      simp [he] at ht
    have hk : ∏ i, (Q i) ^ (A.cycle i).index ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hn i)
    by_contra! hz
    apply hk
    apply Polynomial.funext
    intro x
    have he := (A.weighted_eval P false x).symm.trans (hz (1,x))
    simpa only [profile,Polynomial.eval_prod,Polynomial.eval_pow,Polynomial.eval_zero,Q] using he

end BranchData

end BeyondBox.BranchFactors

end
