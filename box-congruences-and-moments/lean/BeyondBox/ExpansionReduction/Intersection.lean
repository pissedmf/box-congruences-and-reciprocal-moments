module

public import BeyondBox.ExpansionReduction.Degree
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Projecting intersections with a conjugate curve
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

lemma card_group {ι κ : Type*} [DecidableEq κ] {S : Finset ι} {T : Finset κ} {d : ℕ}
    (f : ι → κ) (ht : ∀ w ∈ S, f w ∈ T)
    (hf : ∀ y ∈ T, (S.filter fun w => f w = y).card ≤ d) :
    S.card ≤ T.card * d := by
  have hs : S ⊆ T.biUnion (fun y => S.filter fun w => f w = y) :=
    fun w hw => mem_biUnion.mpr ⟨f w, ht w hw, mem_filter.mpr ⟨hw, rfl⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans (by simpa using sum_le_sum hf))

section Resultant

variable {K : Type*} [Field K] {F G : K[X][Y]} {d : ℕ}

lemma resultant_degree (hf : BoxDeg F d) (hg : BoxDeg G d) :
    (resultant F G).natDegree ≤ 2*d^2 := by
  have hentry (i j : Fin (F.natDegree + G.natDegree)) :
      ((sylvester F G F.natDegree G.natDegree) i j).natDegree ≤ d := by
    induction j using Fin.addCases with
    | left j =>
      rw [sylvester, Matrix.of_apply, Fin.addCases_left]
      split
      · exact (coeff_degree _ _).trans hg.2
      · simp
    | right j =>
      rw [sylvester, Matrix.of_apply, Fin.addCases_right]
      split
      · exact (coeff_degree _ _).trans hf.2
      · simp
  rw [resultant, Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ((sum_le_sum fun i _ => hentry (σ i) i).trans ?_)
  simpa [two_mul, add_mul, sq] using
    Nat.mul_le_mul_right d (Nat.add_le_add hf.1 hg.1)

lemma resultant_nonzero (hir : Irreducible F) (hd : F.natDegree ≠ 0) (h : ¬ F ∣ G) :
    resultant F G ≠ 0 := by
  let φ := algebraMap K[X] (FractionRing K[X])
  have hf : Function.Injective φ := IsFractionRing.injective _ _
  have hi : Irreducible (F.map φ) :=
    (hir.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map.mp hir
  have hc : IsCoprime (F.map φ) (G.map φ) :=
    hi.coprime_iff_not_dvd.mpr fun hh =>
      h ((hir.isPrimitive hd).dvd_of_fraction_map_dvd_fraction_map hh)
  have hh := resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective hf, natDegree_map_eq_of_injective hf,
    resultant_map_map] at hh
  intro h0
  exact hh (by rw [h0, map_zero])

lemma resultant_root {x y : K} (hd : F.natDegree ≠ 0)
    (h : value F x y = 0) (hg : value G x y = 0) :
    (resultant F G).eval y = 0 := by
  obtain ⟨u, v, _, _, hbez⟩ :=
    exists_mul_add_mul_eq_C_resultant F G (le_refl _) (le_refl _) (Or.inl hd)
  have he := congrArg (evalEval y x) hbez
  unfold value at h hg
  simp only [evalEval_add, evalEval_mul, evalEval_C, h, hg, zero_mul, zero_add] at he
  exact he.symm

end Resultant

variable {p d : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)} {F : (Geo p)[X][Y]}

lemma twist_root {x y : ZMod p} (h : value F (up p x) (up p y) = 0) :
    value (twist p F) (up p x) (up p y) = 0 := by
  unfold value at h
  let σ := FiniteField.frobeniusAlgHom (ZMod p) (Geo p)
  have he := map_mapRingHom_evalEval σ.toRingHom F (up p y) (up p x)
  rw [show σ.toRingHom (up p x) = up p x from σ.commutes x,
      show σ.toRingHom (up p y) = up p y from σ.commutes y, h, map_zero] at he
  exact he

/-- A non-rational irreducible component has very few rational points. -/
lemma nonstable_bound (hir : Irreducible F) (hd : F.natDegree ≠ 0)
    (hh : ¬ F ∣ twist p F) (hf : PathFree F) (hb : BoxDeg F d) :
    (sites p A B F).card ≤ 2*d^3 := by
  let P := resultant F (twist p F)
  have hp : P ≠ 0 := resultant_nonzero hir hd hh
  have hdeg : P.natDegree ≤ 2*d^2 := resultant_degree hb (hb.map _)
  let T := B.filter fun y => P.eval (up p y) = 0
  have hT : T.card ≤ 2*d^2 :=
    (card_root_bound hp (up p).injective.injOn fun _ hy => (mem_filter.mp hy).2).trans hdeg
  refine (card_group (S := sites p A B F) (T := T) (d := d) Prod.snd ?_ ?_).trans
    ((Nat.mul_le_mul_right d hT).trans (by rw [show 2 * d ^ 2 * d = 2 * d ^ 3 by ring]))
  · intro w hw
    obtain ⟨hmem,hzero⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨(mem_product.mp hmem).2, resultant_root hd hzero (twist_root hzero)⟩
  intro y _
  refine (card_root_bound (hf.section_ne (up p y)) (f := fun w => up p w.1)
    ?_ ?_).trans (natDegree_map_le.trans hb.1)
  · intro v hv w hw hvw
    exact Prod.ext ((up p).injective hvw)
      (((mem_filter.mp hv).2).trans ((mem_filter.mp hw).2).symm)
  · intro w hw
    obtain ⟨hh',hy⟩ := mem_filter.mp hw
    rw [← hy, sectionAt_eval]
    exact (mem_filter.mp hh').2

end BeyondBox.ExpansionReduction
