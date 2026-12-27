module

public import BeyondBox.FibreFamily.Jets
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Lifts

/-!
# Pole and degree bounds after evaluating the polynomial equation
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K}
  {u v : ℝ} {m n : ℕ} {p q : K[X]}

structure Band (D : Scale K) (A : Subfield K) (p : K[X]) (u : ℝ) (m : ℕ) : Prop where
  ground : ∀ i, p.coeff i ∈ A
  high : ∀ i, D.high (p.coeff i) (-u)
  degree : p.natDegree ≤ m

namespace Band

theorem weak (h : Band D A p u m) (hv : u ≤ v) (hn : m ≤ n) : Band D A p v n :=
  ⟨h.ground,fun i => D.lower (h.high i) (neg_le_neg hv),h.degree.trans hn⟩

theorem add (h : Band D A p u m) (g : Band D A q u m) : Band D A (p+q) u m := by
  constructor
  · intro i
    rw [coeff_add]
    exact A.add_mem (h.ground i) (g.ground i)
  · intro i
    rw [coeff_add]
    exact D.add (h.high i) (g.high i)
  exact (natDegree_add_le _ _).trans (max_le h.degree g.degree)

theorem sum {ι : Type} {s : Finset ι} {f : ι → K[X]}
    (h : ∀ i ∈ s, Band D A (f i) u m) : Band D A (∑ i ∈ s, f i) u m := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨fun i => by rw [coeff_zero]; exact A.zero_mem,
      fun i => by rw [coeff_zero]; exact D.zero _,by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h _ (mem_insert_of_mem hj)))

theorem mul (h : Band D A p u m) (g : Band D A q v n) :
    Band D A (p*q) (u+v) (m+n) := by
  constructor
  · intro i
    rw [coeff_mul]
    exact A.sum_mem fun j _ => A.mul_mem (h.ground _) (g.ground _)
  · intro i
    rw [coeff_mul,neg_add]
    exact D.sum fun j _ => D.mul (h.high _) (g.high _)
  exact natDegree_mul_le.trans (Nat.add_le_add h.degree g.degree)

theorem pow (h : Band D A p u m) (k : ℕ) : Band D A (p^k) (k*u) (k*m) := by
  induction k with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul,zero_mul]
    constructor
    · intro i
      rw [coeff_one]
      split
      · exact A.one_mem
      exact A.zero_mem
    · intro i
      rw [coeff_one,neg_zero]
      split
      · exact D.one
      exact D.zero _
    simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul,Nat.succ_mul]
    exact ih.mul h

theorem coeff_action {B : Derivation ℤ K K} {z : K} {S : Set K}
    (h : Band D A p u m) (hb : Allowed D A z S B) : Band D A (vary B p) u m :=
  ⟨fun i => hb.ground _ (h.ground i),fun i => hb.good _ _ (h.high i),
    (degree_vary B p).trans h.degree⟩

theorem plane {R : Type} [CommRing R] (φ : R →+* K[X]) (P : Plane R)
    {d : ℕ} (hd : P.totalDegree ≤ d) (f : Fin 2 → K[X]) (hu : 0 ≤ u)
    (h : ∀ e ∈ P.support, Band D A (φ (P.coeff e)) v n)
    (g : ∀ j, Band D A (f j) u m) :
    Band D A (MvPolynomial.eval₂Hom φ f P) (v+d*u) (n+d*m) := by
  change Band D A (P.eval₂ φ f) _ _
  rw [MvPolynomial.eval₂_eq']
  apply Band.sum
  intro e he
  have he' := (MvPolynomial.le_totalDegree he).trans hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at he'
  rw [Fin.prod_univ_two]
  have hc : (e 0:ℝ)+e 1 ≤ d := by exact_mod_cast he'
  refine ((h _ he).mul (((g 0).pow (e 0)).mul ((g 1).pow (e 1)))).weak ?_ ?_
  · rw [← add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hu)
  rw [← add_mul]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ he')

theorem normalize (h : Band D A p u m) {c : K} (hc : c ∈ A) (hu : D.high c 0) :
    Band D A (C c * p) u m := by
  constructor
  · intro i
    rw [coeff_C_mul]
    exact A.mul_mem hc (h.ground i)
  · intro i
    rw [coeff_C_mul]
    exact D.lower (D.mul hu (h.high i)) (by simp)
  exact (natDegree_C_mul_le _ _).trans h.degree

theorem descend (h : Band D A p u m) (z : K) {a : ℕ} (ha : X^a ∣ p) :
    ∃ q : Polynomial A, aeval z q = p.eval z ∧ q.natDegree ≤ m ∧ X^a ∣ q ∧
      ∀ i, D.high (q.coeff i) (-u) := by
  have hl : p ∈ lifts A.subtype :=
    p.lifts_iff_coeff_lifts.mpr fun i => ⟨⟨_,h.ground i⟩,rfl⟩
  obtain ⟨q,hq⟩ := hl
  have he : q.map A.subtype = p := hq
  have hc (i) : (q.coeff i:K) = p.coeff i := by
    rw [← he,coeff_map]
    rfl
  refine ⟨q,?_,?_,?_,fun i => by rw [hc]; exact h.high i⟩
  · rw [aeval_def,eval₂_eq_eval_map,← he]
    rfl
  · rw [← natDegree_map_eq_of_injective A.subtype_injective,he]
    exact h.degree
  rw [X_pow_dvd_iff]
  intro i hi
  exact Subtype.ext ((hc i).trans (X_pow_dvd_iff.mp ha i hi))

end Band

end BeyondBox.FibreFamily
