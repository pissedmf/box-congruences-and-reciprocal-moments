module

public import BeyondBox.ArithmeticChart.Step

/-!
# The free last coordinate and the full one-step projection
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {F : Type*} [Field F] {m M d o r t : ℕ}
  {x : Fin m → F} {z : F} {P T : Finset (Form (Fin (m+1)))}

theorem small_value [CharZero F] {f : F[X]} {N : ℕ} (h : f ≠ 0)
    (hd : f.natDegree < N) : ∃ a : ℕ, a < N ∧ f.eval (a:F) ≠ 0 := by
  by_contra! he
  let i (j : Fin N) : f.roots.toFinset :=
    ⟨j.val,Multiset.mem_toFinset.mpr ((mem_roots h).mpr (he _ j.isLt))⟩
  have hi : Function.Injective i :=
    fun _ _ hu => Fin.ext (Nat.cast_injective (R := F) (congrArg Subtype.val hu))
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin,Fintype.card_coe] at hc
  exact hd.not_ge (hc.trans ((Multiset.toFinset_card_le _).trans (card_roots' _)))

theorem choose_integer [CharZero F] (ht : ∀ Q ∈ T, Cost M t Q) (hs : t < M)
    (hc : T.card ≤ M^o) (hu : ∀ f : T, fibre x (dropFirst f.val) ≠ 0) :
    ∃ a : ℕ, a < M^(o+1) ∧ passes (Fin.cons (a:F) x) T := by
  let g (f : T) := fibre x (dropFirst f.val)
  have hM : 0 < M := Nat.zero_lt_of_lt hs
  have hd : (∏ f, g f).natDegree < M^(o+1) := by
    refine (natDegree_prod_le (s := univ) (f := g)).trans_lt
      ((sum_le_card_nsmul (univ : Finset T) (fun f => (g f).natDegree) t
        fun f _ => (ht f.val f.property).fibre_degree x).trans_lt ?_)
    rw [smul_eq_mul,card_univ,Fintype.card_coe,pow_succ]
    exact (Nat.mul_le_mul_right t hc).trans_lt (Nat.mul_lt_mul_of_pos_left hs (by positivity))
  obtain ⟨a,ha,h⟩ := small_value (f := ∏ f, g f) (prod_ne_zero_iff.mpr (fun f _ => hu f)) hd
  rw [eval_prod,prod_ne_zero_iff] at h
  refine ⟨a,ha,fun f hf => ?_⟩
  rw [← fibre_result]
  exact h ⟨f,hf⟩ (mem_univ _)

def integerEquation (m a : ℕ) : OneVar (Fin m) := X - C (MvPolynomial.C (a:ℤ))

theorem integer_short {a : ℕ} (ha : a < M^(o+1)) :
    Short M (nextRelation d o) (integerEquation m a) := by
  intro j
  rw [integerEquation,coeff_sub,coeff_X,coeff_C]
  apply Cost.mono _ (le_max_right _ _)
  apply Cost.sub
  · split
    · exact Cost.one.mono (Nat.zero_le _)
    · exact Cost.zero
  · split
    · exact Cost.const (by rw [Int.natAbs_natCast];exact ha.le)
    · exact Cost.zero

theorem integer_fibre (x : Fin m → F) (a : ℕ) :
    fibre x (integerEquation m a) = X - C (a:F) := by
  rw [fibre,integerEquation,Polynomial.map_sub,map_X,map_C,evaluate,MvPolynomial.eval₂Hom_C,
    Int.coe_castRingHom,Int.cast_natCast]

theorem free_step (hm : 2 ≤ M) (hp : ∀ Q ∈ P, Cost M d Q)
    (ht : ∀ Q ∈ T, Cost M t Q) (hc : T.card ≤ M^o) (hs : t < M)
    (hu : passes (Fin.cons z x) T) (hn : ∀ Q ∈ P, fibre x (dropFirst Q) = 0) :
    Step M d o t P T x := by
  have hh (f : T) : fibre x (dropFirst f.val) ≠ 0 := by
    intro he
    apply hu f f.property
    rw [← fibre_result,he,eval_zero]
  obtain ⟨B,hB,hb,hb',hy⟩ := select_tests (fun f : T => dropFirst f.val)
    (fun f => (ht f f.property).dropped) hh
  refine ⟨allCoeffs P dropFirst,B,?_,fun g hg => (hb g hg).mono (le_max_left _ _),?_,
    (all_vanish P dropFirst).mpr hn,hb',?_⟩
  · exact all_cost fun g hg => (hp g hg).dropped.mono (le_max_left _ _)
  · rw [Fintype.card_coe] at hB
    exact (hB.trans hc).trans (pow_le_pow_right₀ (by omega) (le_max_left _ _))
  · intro y he ht'
    obtain ⟨a,ha,hh⟩ := choose_integer ht hs hc (hy y ht')
    refine ⟨a,integerEquation m a,integer_short ha,?_,?_,?_,?_,hh⟩
    · rw [integer_fibre,natDegree_X_sub_C];exact Nat.zero_lt_one
    · rw [integer_fibre,natDegree_X_sub_C];omega
    · rw [integer_fibre,eval_sub,eval_X,eval_C,sub_self]
    · intro g hg
      rw [← fibre_result,(all_vanish _ _).mp he g hg,eval_zero]

/-- The costs nextClosed, nextCount and nextRelation do not depend on t. -/
theorem project (hm : 2 ≤ M) (hp : ∀ Q ∈ P, Cost M d Q) (ht : ∀ Q ∈ T, Cost M t Q)
    (hc : T.card ≤ M^o) (hs : t < M) (hx : Fin.cons z x ∈ locus P F)
    (hu : passes (Fin.cons z x) T) : Step M d o t P T x := by
  by_cases hn : ∃ Q ∈ P, fibre x (dropFirst Q) ≠ 0
  · exact bounded_step hm hp ht hc hx hu hn
  push Not at hn
  exact free_step hm hp ht hc hs hu hn

end BeyondBox.ArithmeticChart
