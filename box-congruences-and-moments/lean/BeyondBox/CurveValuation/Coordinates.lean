module

public import BeyondBox.CurveValuation.Generator
public import BeyondBox.CurveValuation.Regular

@[expose] public section

noncomputable section

section

/-!
# Simultaneous decomposition and a polynomial parametrization with inverse
-/

open Polynomial IntermediateField
open scoped Classical

namespace BeyondBox.CurveValuation

variable {K : Type} [Field K]

theorem comp_faithful {q : K[X]} (hq : 0 < q.natDegree) :
    Function.Injective (compRingHom q) := by
  intro u v he
  have h : (u-v).comp q = 0 := by rw [sub_comp,sub_eq_zero]; exact he
  rcases comp_eq_zero_iff.mp h with h|⟨_,h⟩
  · exact sub_eq_zero.mp h
  exact (hq.ne' (by rw [h,natDegree_C])).elim

theorem asRat_comp (p q : K[X]) :
    aeval (asRat K q) p = asRat K (p.comp q) := by
  dsimp only [asRat]
  rw [← RatFunc.aeval_X_left_eq_algebraMap,← RatFunc.aeval_X_left_eq_algebraMap,
    aeval_comp]

theorem decompose {p q : K[X]} (hq : 0 < q.natDegree) (he : asRat K p ∈ K⟮asRat K q⟯) :
    ∃ u : K[X], u.comp q = p := by
  have ht : Transcendental K (asRat K q) := RatFunc.transcendental_of_ne_C _ (by
    rintro ⟨a,ha⟩
    apply nontrivial_of_polynomial hq (mem_adjoin_simple_self K (asRat K q))
    rw [ha]
    exact adjoin_simple_eq_bot_iff.mpr (IntermediateField.algebraMap_mem _ a))
  obtain ⟨r,s,hs,hcop,hr⟩ := simple_fraction ht he
  rw [asRat_comp,asRat_comp,← map_mul] at hr
  have hd := RatFunc.algebraMap_injective K hr
  have hu : IsUnit (s.comp q) :=
    (hcop.symm.map (compRingHom q)).isUnit_of_dvd (by
      change s.comp q ∣ r.comp q
      rw [hd]
      exact dvd_mul_left _ _)
  have hz := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_comp] at hz
  have hz' := (Nat.mul_eq_zero.mp hz).resolve_right hq.ne'
  have hsc := eq_C_of_natDegree_eq_zero hz'
  have hsn : s.coeff 0 ≠ 0 := fun h => hs (by rw [hsc,h,map_zero])
  rw [hsc,C_comp] at hd
  refine ⟨r * C (s.coeff 0)⁻¹,?_⟩
  rw [mul_comp,C_comp,hd,mul_assoc,← map_mul,mul_inv_cancel₀ hsn,map_one,mul_one]

theorem asRat_value (p : Fin 2 → K[X]) (A : Plane K) :
    asRat K (Chart.value p A) = MvPolynomial.aeval (asRat K ∘ p) A := by
  induction A using MvPolynomial.induction_on with
  | C a => rw [Chart.value,MvPolynomial.aeval_C,MvPolynomial.aeval_C]; exact asRat_C a
  | add _ _ h g => rw [Chart.value,map_add,map_add,h,g,map_add]
  | mul_X _ i h =>
    rw [Chart.value,map_mul,map_mul,h,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    rfl

theorem comp_value (p : Fin 2 → K[X]) (A : Plane K) (q : K[X]) :
    (Chart.value p A).comp q = Chart.value (fun i => (p i).comp q) A := by
  induction A using MvPolynomial.induction_on with
  | C a => rw [Chart.value,Chart.value,MvPolynomial.aeval_C,MvPolynomial.aeval_C,
      algebraMap_eq,C_comp]
  | add _ _ h g => rw [Chart.value,Chart.value,map_add,add_comp,h,g,map_add]
  | mul_X _ i h =>
    rw [Chart.value,Chart.value,map_mul,mul_comp,h,map_mul,MvPolynomial.aeval_X,
      MvPolynomial.aeval_X]

end BeyondBox.CurveValuation

end

section

/-!
# An explicit regular inverse from any path through the smooth point
-/

open Polynomial IntermediateField
open scoped Classical

namespace BeyondBox.CurveValuation

variable {K : Type} [Field K]

theorem origin_generator [IsAlgClosed K] {E : IntermediateField K (RatFunc K)}
    {p : K[X]} (hp : 0 < p.natDegree) (he : asRat K p ∈ E) :
    ∃ q : K[X], E = K⟮asRat K q⟯ ∧ q.eval 0 = 0 ∧ 0 < q.natDegree := by
  obtain ⟨r,hr⟩ := generator hp he
  let q := r + C (-(r.eval 0))
  have hq : E = K⟮asRat K q⟯ := by
    unfold q
    rw [map_add,asRat_C,adjoin_simple_add_algebraMap]
    exact hr
  refine ⟨q,hq,by simp [q],?_⟩
  by_contra! h
  apply nontrivial_of_polynomial hp he
  rw [hq,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),asRat_C]
  exact adjoin_simple_eq_bot_iff.mpr (IntermediateField.algebraMap_mem _ _)

theorem inverse_of_field (p u : Fin 2 → K[X]) (q : K[X]) (hq : 0 < q.natDegree)
    (hu : ∀ i, (u i).comp q = p i)
    (he : asRat K q ∈ IntermediateField.adjoin K (Set.range (asRat K ∘ p))) :
    ∃ A B, Chart.inverse u A B := by
  obtain ⟨A,B,he⟩ := (mem_adjoin_range_iff _ _ _).mp he
  rw [← asRat_value,← asRat_value] at he
  have hn : asRat K (Chart.value p B) ≠ 0 := by
    intro h
    rw [h,div_zero] at he
    exact RatFunc.algebraMap_ne_zero (ne_zero_of_natDegree_gt hq) he
  rw [eq_div_iff hn,mul_comm,← map_mul] at he
  refine ⟨A,B,?_,?_⟩
  · intro hz
    apply hn
    have h := comp_value u B q
    rw [hz,zero_comp,show (fun i => (u i).comp q) = p from funext hu] at h
    rw [← h,map_zero]
  apply comp_faithful hq
  change (Chart.value u B * X).comp q = (Chart.value u A).comp q
  rw [mul_comp,X_comp,comp_value,comp_value,show (fun i => (u i).comp q) = p from funext hu]
  exact RatFunc.algebraMap_injective K he

theorem coordinates [IsAlgClosed K] (T : Chart K) (p : Fin 2 → K[X])
    (hp : 0 < (p 0).natDegree) (hx : ∀ i, (p i).eval 0 = T.x i)
    (hf : Chart.value p T.H = 0) :
    ∃ u : Fin 2 → K[X], 0 < (u 0).natDegree ∧ (∀ i, (u i).eval 0 = T.x i) ∧
      Chart.value u T.H = 0 ∧ (∀ i, (u i).natDegree ≤ (p i).natDegree) ∧
      ∃ A B : Plane K, MvPolynomial.eval T.x B ≠ 0 ∧
        Chart.value u B * X = Chart.value u A := by
  let E := adjoin K (Set.range (asRat K ∘ p))
  have he (i) : asRat K (p i) ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  obtain ⟨q,hq,hz,hd⟩ := origin_generator hp (he 0)
  choose u hu using fun i => decompose hd (show asRat K (p i) ∈ K⟮asRat K q⟯ by
    rw [← hq]; exact he i)
  have hdeg (i) : (p i).natDegree = (u i).natDegree * q.natDegree := by
    rw [← hu,natDegree_comp]
  have hpos : 0 < (u 0).natDegree := by
    rw [hdeg] at hp
    exact Nat.pos_of_ne_zero (left_ne_zero_of_mul hp.ne')
  have ho (i) : (u i).eval 0 = T.x i := by rw [← hx,← hu,eval_comp,hz]
  have hH : Chart.value u T.H = 0 := by
    apply comp_faithful hd
    rw [map_zero]
    change (Chart.value u T.H).comp q = 0
    rw [comp_value,show (fun i => (u i).comp q) = p from funext hu,hf]
  have hm : asRat K q ∈ E := by rw [hq]; exact mem_adjoin_simple_self _ _
  exact ⟨u,hpos,ho,hH,fun i => by rw [hdeg]; exact Nat.le_mul_of_pos_right _ hd,
    T.regular u ho hpos hH (inverse_of_field p u q hd hu hm)⟩

end BeyondBox.CurveValuation

end
