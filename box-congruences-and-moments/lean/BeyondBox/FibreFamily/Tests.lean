module

public import BeyondBox.FibreFamily.Witness
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Stability of every fixed polynomial test at a positive depth
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K σ : Type} [Field K] {D W : Scale K} {A : Subfield K}
  {x y u v z : K} {a b δ t : ℝ}

structure Close (D : Scale K) (x y : K) (a δ : ℝ) : Prop where
  first : D.high x (-a)
  last : D.high y (-a)
  change : D.high (y-x) (δ-a)

namespace Close

theorem weaken (h : Close D x y a δ) (hab : a ≤ b) : Close D x y b δ :=
  ⟨D.lower h.first (by linarith),D.lower h.last (by linarith),D.lower h.change (by linarith)⟩

theorem same (h : D.high x (-a)) : Close D x x a δ :=
  ⟨h,h,by rw [sub_self]; exact D.zero _⟩

theorem add (h : Close D x y a δ) (g : Close D u v a δ) : Close D (x+u) (y+v) a δ := by
  refine ⟨D.add h.first g.first,D.add h.last g.last,?_⟩
  rw [add_sub_add_comm]
  exact D.add h.change g.change

theorem mul (h : Close D x y a δ) (g : Close D u v b δ) :
    Close D (x*u) (y*v) (a+b) δ := by
  refine ⟨D.lower (D.mul h.first g.first) (by linarith),
    D.lower (D.mul h.last g.last) (by linarith),?_⟩
  rw [show y*v-x*u = (y-x)*v + x*(v-u) by ring]
  exact D.add (D.lower (D.mul h.change g.last) (by linarith))
    (D.lower (D.mul h.first g.change) (by linarith))

theorem pow (h : Close D x y a δ) (n : ℕ) : Close D (x^n) (y^n) (n*a) δ := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    exact same (by simpa using D.one)
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → K}
    (h : ∀ i ∈ s, Close D (f i) (g i) a δ) :
    Close D (∑ i ∈ s, f i) (∑ i ∈ s, g i) a δ := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact same (D.zero _)
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h _ (mem_insert_of_mem hj)))

theorem product {ι : Type*} {s : Finset ι} {f g : ι → K} {w : ι → ℝ}
    (h : ∀ i ∈ s, Close D (f i) (g i) (w i) δ) :
    Close D (∏ i ∈ s, f i) (∏ i ∈ s, g i) (∑ i ∈ s, w i) δ := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty,sum_empty]
    exact same (by rw [neg_zero]; exact D.one)
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h _ (mem_insert_of_mem hj)))

theorem polynomial (P : MvPolynomial σ ℤ) {f g : σ → K} (ha : 0 ≤ a)
    (h : ∀ i, Close D (f i) (g i) a δ) :
    Close D (MvPolynomial.eval₂Hom (Int.castRingHom K) f P)
      (MvPolynomial.eval₂Hom (Int.castRingHom K) g P) (P.totalDegree*a) δ := by
  change Close D (P.eval₂ (Int.castRingHom K) f) (P.eval₂ (Int.castRingHom K) g) _ _
  rw [MvPolynomial.eval₂_eq,MvPolynomial.eval₂_eq]
  apply sum
  intro e he
  have hc : Close D ((Int.castRingHom K) (P.coeff e)) ((Int.castRingHom K) (P.coeff e)) 0 δ :=
    same (by rw [neg_zero]; exact D.integer _)
  apply (hc.mul (product (s := e.support) (fun i _ => (h i).pow (e i)))).weaken
  rw [zero_add,← sum_mul,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (MvPolynomial.le_totalDegree he)) ha

theorem transfer (h : Close D x y a δ) (hx : D.Exact x t) (ht : t < δ-a) :
    D.Exact y t := by
  have he := hx.add_more h.change ht
  rwa [show x+(y-x)=y by ring] at he

end Close

end BeyondBox.FibreFamily
