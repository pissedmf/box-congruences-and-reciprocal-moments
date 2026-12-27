module

public import BeyondBox.GranvilleTwists.IntegralCount
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finsupp.Weight

/-!
# Equations for the complex plane coincidence curves
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

namespace Plane

abbrev Poly := MvPolynomial Bool ℂ

def xy (x y : ℂ) : Bool → ℂ
  | false => x
  | true => y

variable {f : Polynomial ℤ} {m l : ℕ}

def coord (z : IPair f) : Bool → ℂ := xy z.1.val z.2.val

def pull (f : Polynomial ℤ) (i : Bool) : Poly :=
  ∑ k ∈ range (f.natDegree+1), C (f.coeff k : ℂ) * X i ^ k

def equation (f : Polynomial ℤ) (m l : ℕ) : Poly :=
  C ((l:ℂ)^2)*pull f false - C ((m:ℂ)^2)*pull f true

theorem degree_pull (f : Polynomial ℤ) (i : Bool) :
    (pull f i).totalDegree ≤ f.natDegree := by
  apply totalDegree_finsetSum_le
  intro k hk
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, totalDegree_X_pow]
  exact Nat.le_of_lt_succ (mem_range.mp hk)

theorem degree_equation (f : Polynomial ℤ) (m l : ℕ) :
    (equation f m l).totalDegree ≤ f.natDegree := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact degree_pull f false)
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact degree_pull f true)

theorem eval_pull (f : Polynomial ℤ) (i : Bool) (x : Bool → ℂ) :
    eval x (pull f i) = (complexForm f).eval (x i) := by
  rw [pull, map_sum,complexForm,Polynomial.eval_map,Polynomial.eval₂_eq_sum_range]
  simp only [map_mul,eval_C,map_pow,eval_X,Int.coe_castRingHom]

theorem eval_equation (f : Polynomial ℤ) (m l : ℕ) (x y : ℂ) :
    eval (xy x y) (equation f m l) = (l:ℂ)^2*(complexForm f).eval x -
      (m:ℂ)^2*(complexForm f).eval y := by
  simp only [equation,map_sub,map_mul,eval_C,eval_pull,xy]

theorem eval_int (f : Polynomial ℤ) (x : ℤ) :
    (complexForm f).eval (x:ℂ) = ((f.eval x:ℤ):ℂ) :=
  Polynomial.eval_map_apply (Int.castRingHom ℂ) x

theorem nonroot (x : IArg f) : (complexForm f).eval (x.val:ℂ) ≠ 0 := by
  rw [eval_int]
  exact_mod_cast x.property

theorem equation_zero {z : IPair f} (he : planeEq f m l z) :
    eval (coord z) (equation f m l) = 0 := by
  rw [coord,eval_equation,eval_int,eval_int,sub_eq_zero]
  exact_mod_cast he

theorem equation_ne (x : IArg f) (hl : 0 < l) {r : ℂ}
    (hr : (complexForm f).eval r = 0) : equation f m l ≠ 0 := by
  intro he
  have h := eval_equation f m l x.val r
  rw [he,map_zero,hr,mul_zero,sub_zero] at h
  exact mul_ne_zero (by positivity) (nonroot x) h.symm

/-- A polynomial of degree at most one is affine on every line. -/
theorem affine_eval {Q : Poly} (hQ : Q.totalDegree ≤ 1) (x y : Bool → ℂ) (t : ℂ) :
    eval (fun i ↦ x i + t*(y i-x i)) Q =
      eval x Q + t * (eval y Q - eval x Q) := by
  rw [Q.as_sum,map_sum,map_sum,map_sum,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro d hd
  have h : d.sum (fun _ n ↦ n) ≤ 1 := (le_totalDegree hd).trans hQ
  rcases Nat.eq_zero_or_pos (d.sum (fun _ n ↦ n)) with h₀ | h₁
  · have hz : d = 0 := (Finsupp.degree_eq_zero_iff d).mp h₀
    subst d
    simp
  · obtain ⟨i,rfl⟩ := (Finsupp.sum_eq_one_iff _).mp (le_antisymm h h₁)
    simp [eval_monomial]
    ring

theorem line_identity {Q : Poly} (hQ : Q.totalDegree = 1)
    (hd : Q ∣ equation f m l) {z w : IPair f}
    (hz : eval (coord z) Q = 0) (hw : eval (coord w) Q = 0) (t : ℂ) :
    (l:ℂ)^2*(complexForm f).eval (z.1.val + t*((w.1.val:ℂ)-z.1.val)) =
      (m:ℂ)^2*(complexForm f).eval (z.2.val + t*((w.2.val:ℂ)-z.2.val)) := by
  let x := fun i ↦ coord z i + t*(coord w i-coord z i)
  have he : eval x Q = 0 := by
    unfold x
    rw [affine_eval hQ.le,hz,hw]
    ring
  have hp : eval x (equation f m l) = 0 := by
    obtain ⟨R,hR⟩ := hd
    rw [hR,map_mul,he,zero_mul]
  have hx : x = xy (z.1.val + t*((w.1.val:ℂ)-z.1.val))
      (z.2.val + t*((w.2.val:ℂ)-z.2.val)) := by
    funext i
    cases i <;> rfl
  rw [hx,eval_equation,sub_eq_zero] at hp
  exact hp

end Plane

end BeyondBox.GranvilleTwists
