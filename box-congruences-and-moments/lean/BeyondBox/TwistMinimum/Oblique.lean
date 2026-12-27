module

public import BeyondBox.TwistPlanar.Main
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Determinant

/-!
# Oblique sections of the actual quartic window
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.TwistFrames BeyondBox.TwistPlanar BeyondBox.TwistAsymptotic
open scoped Classical

namespace BeyondBox.TwistMinimum

/-- Real linear combination in the chosen basis. -/
def chart (v w : Vec) : Plane →ₗ[ℝ] Plane :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![(v.1:ℝ), (w.1:ℝ); (v.2:ℝ), (w.2:ℝ)]

theorem chart_apply (v w : Vec) (p : Plane) :
    chart v w p = ((v.1:ℝ)*p.1 + w.1*p.2,(v.2:ℝ)*p.1 + w.2*p.2) :=
  Matrix.toLin_finTwoProd_apply _ _ _ _ _

theorem chart_det (v w : Vec) :
    LinearMap.det (chart v w) = (TwistDirections.cross v w:ℝ) := by
  simp [chart, LinearMap.det_toLin, Matrix.det_fin_two_of, TwistDirections.cross]

def patch (A B : ℤ) (η U : ℝ) (v w : Vec) := chart v w ⁻¹' win A B η U

theorem measurable_patch (A B : ℤ) (η U : ℝ) (v w : Vec) : MeasurableSet (patch A B η U v w) := by
  apply MeasurableSet.preimage _ (chart v w).continuous_of_finiteDimensional.measurable
  exact (measurableSet_Ioc.preimage (realQ_continuous A B).measurable).inter
    ((measurableSet_le continuous_fst.abs.measurable measurable_const).inter
      (measurableSet_le continuous_snd.abs.measurable measurable_const))

private theorem combine {P Q : ℝ → Prop} {m n : ℕ} (hp : Cuts P m) (hq : Cuts Q n) :
    Cuts (fun x => P x ∧ Q x) (m+n) := by
  obtain ⟨s,hs,h⟩ := hp
  obtain ⟨t,ht,k⟩ := hq
  refine ⟨s ∪ t, (card_union_le _ _).trans (Nat.add_le_add hs ht), ?_⟩
  intro x y hxy hne
  by_cases he : P x ↔ P y
  · obtain ⟨z,hz,hz'⟩ := k x y hxy (fun hf => hne (and_congr he hf))
    exact ⟨z, mem_union_right _ hz, hz'⟩
  obtain ⟨z,hz,hz'⟩ := h x y hxy he
  exact ⟨z, mem_union_left _ hz, hz'⟩

private theorem cuts_level (p : ℝ[X]) {n : ℕ} (hp : p.natDegree ≤ n) (c : ℝ) :
    Cuts (fun x => c < p.eval x) n := by
  refine ⟨(p - C c).roots.toFinset, ?_, ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      ((natDegree_sub_le _ _).trans (max_le hp (by simp))))
  intro x y hxy hne
  have hz : p - C c ≠ 0 := by
    intro he
    simp only [sub_eq_zero.mp he, eval_C, iff_self, not_true_eq_false] at hne
  have hi : c ∈ (fun z => p.eval z) '' Set.Icc x y := by
    by_cases hx : c < p.eval x
    · have hy : p.eval y ≤ c := le_of_not_gt fun hy => hne (iff_of_true hx hy)
      exact intermediate_value_Icc' hxy p.continuousOn ⟨hy, hx.le⟩
    have hy : c < p.eval y := by
      by_contra hy
      exact hne (iff_of_false hx hy)
    exact intermediate_value_Icc hxy p.continuousOn ⟨le_of_not_gt hx, hy.le⟩
  obtain ⟨z,hz',he⟩ := hi
  refine ⟨z, Multiset.mem_toFinset.mpr ((mem_roots hz).mpr ?_), hz'⟩
  change (p - C c).eval z = 0
  rw [eval_sub, eval_C, sub_eq_zero]
  exact he

private theorem cuts_upper (p : ℝ[X]) {n : ℕ} (hp : p.natDegree ≤ n) (d : ℝ) :
    Cuts (fun x => p.eval x ≤ d) n := by
  obtain ⟨s,hs,h⟩ := cuts_level p hp d
  refine ⟨s,hs,?_⟩
  intro x y hxy hne
  exact h x y hxy fun he => hne (by simpa only [not_lt] using not_congr he)

private theorem cuts_abs (p : ℝ[X]) (hp : p.natDegree ≤ 1) (d : ℝ) :
    Cuts (fun x => |p.eval x| ≤ d) 2 := by
  have hn : (-p).natDegree ≤ 1 := by simpa only [natDegree_neg] using hp
  simpa only [eval_neg, neg_le, abs_le] using combine (cuts_upper _ hn d) (cuts_upper _ hp d)

private def polyQ (A B : ℤ) (p q : ℝ[X]) : ℝ[X] :=
  q * (p^3 + C (A:ℝ) * p * q^2 + C (B:ℝ) * q^3)

private theorem degree_bound (A B : ℤ) {p q : ℝ[X]}
    (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1) : (polyQ A B p q).natDegree ≤ 4 :=
  natDegree_mul_le_of_le hq (natDegree_add_le_of_le
    (natDegree_add_le_of_le (natDegree_pow_le_of_le 3 hp)
      (natDegree_mul_le_of_le
        (natDegree_mul_le_of_le (natDegree_C (A:ℝ)).le hp)
        (natDegree_pow_le_of_le 2 hq)))
    (natDegree_mul_le_of_le (natDegree_C (B:ℝ)).le (natDegree_pow_le_of_le 3 hq)))

private theorem cuts_section (A B : ℤ) (η U : ℝ) {p q : ℝ[X]}
    (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1) :
    Cuts (fun x => (p.eval x,q.eval x) ∈ win A B η U) 12 := by
  have h := degree_bound A B hp hq
  simpa only [win, Set.mem_ofPred_eq, polyQ, realQ, realG, eval_mul, eval_pow, eval_C,
    eval_add] using combine (combine (cuts_level _ h (η^2 * U^4)) (cuts_upper _ h (U^4)))
      (combine (cuts_abs _ hp (U/η)) (cuts_abs _ hq (U/η)))

private theorem affine_degree (a b : ℝ) : (C a * X + C b).natDegree ≤ 1 :=
  natDegree_add_le_of_le (natDegree_mul_le_of_le (natDegree_C a).le natDegree_X_le)
    (natDegree_C b).le

theorem horizontal (A B : ℤ) (η U : ℝ) (v w : Vec) (b : ℝ) :
    Cuts (fun x => (x,b) ∈ patch A B η U v w) 12 := by
  simpa only [patch, Set.mem_preimage, chart_apply, eval_C, eval_add, eval_mul, eval_X] using
    cuts_section A B η U (affine_degree v.1 (w.1*b)) (affine_degree v.2 (w.2*b))

theorem vertical (A B : ℤ) (η U : ℝ) (v w : Vec) (a : ℝ) :
    Cuts (fun y => (a,y) ∈ patch A B η U v w) 12 := by
  simpa only [patch, Set.mem_preimage, chart_apply, eval_C, eval_add, eval_mul, eval_X,
    add_comm ((v.1:ℝ)*a), add_comm ((v.2:ℝ)*a)] using
    cuts_section A B η U (affine_degree w.1 (v.1*a)) (affine_degree w.2 (v.2*a))

end BeyondBox.TwistMinimum
