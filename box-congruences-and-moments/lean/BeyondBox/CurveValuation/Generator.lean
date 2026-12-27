module

public import Mathlib.FieldTheory.RatFunc.Luroth
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

noncomputable section

section

/-!
# A pole of a rational parameter yields a polynomial generator
-/

open Polynomial IntermediateField
open scoped Classical

namespace BeyondBox.CurveValuation

variable {K : Type} [Field K]

abbrev asRat (K : Type) [Field K] := algebraMap K[X] (RatFunc K)

theorem asRat_C (a : K) : asRat K (C a) = algebraMap K (RatFunc K) a :=
  (IsScalarTower.algebraMap_apply K K[X] (RatFunc K) a).symm

theorem polynomial_root (q : K[X][X]) {z : RatFunc K}
    (he : aeval z q = 0) (hu : IsUnit q.leadingCoeff) :
    ∃ p : K[X], asRat K p = z := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_leadingCoeff_smul q z he)
  refine ⟨↑u⁻¹ * p,?_⟩
  change asRat K p = _ at hp
  rw [map_mul,hp,← hu,Algebra.smul_def,← mul_assoc]
  change asRat K _ * asRat K _ * z = z
  rw [← map_mul,Units.inv_mul,map_one,one_mul]

theorem integral_preimage {p : K[X]} (hp : 0 < p.natDegree)
    {g : RatFunc K} {y : K[X]} (he : aeval g p = asRat K y) :
    ∃ q : K[X], asRat K q = g := by
  apply polynomial_root (p.map (algebraMap K K[X]) - C y)
  · rw [map_sub,aeval_map_algebraMap,aeval_C,he,sub_self]
  have hlt : degree (C y) < degree (p.map (algebraMap K K[X])) :=
    degree_C_le.trans_lt (by rw [← natDegree_pos_iff_degree_pos,natDegree_map]; exact hp)
  have hu : IsUnit p.leadingCoeff :=
    isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))
  rw [leadingCoeff_sub_of_degree_lt hlt,leadingCoeff_map_of_leadingCoeff_ne_zero _
    (hu.map _).ne_zero]
  exact hu.map _

theorem reciprocal_root (q : K[X][X]) {z : RatFunc K}
    (he : aeval z q = 0) (hu : IsUnit (q.coeff 0)) :
    ∃ p : K[X], asRat K p = z⁻¹ := by
  by_cases hz : z = 0
  · exact ⟨0,by simp [hz]⟩
  let : Invertible z := invertibleOfNonzero hz
  apply polynomial_root q.reverse
  · rw [← invOf_eq_inv]
    exact (eval₂_reverse_eq_zero_iff (asRat K) z q).mpr he
  rwa [reverse_leadingCoeff,trailingCoeff_eq_coeff_zero hu.ne_zero]

/-- If a composition has no finite poles, a selected pole on the intermediate
line pulls back to infinity. Reversing a translated relation proves this
without a choice of local coordinates on a projective model. -/
theorem pole {p : K[X]} {g : RatFunc K} (r s : K[X])
    (he : aeval g r = asRat K p * aeval g s)
    (a : K) (hr : r.eval a ≠ 0) (hs : s.eval a = 0) :
    ∃ q : K[X], asRat K q = (g - asRat K (C a))⁻¹ := by
  let q := r.map (algebraMap K K[X]) - C p * s.map (algebraMap K K[X])
  apply reciprocal_root (taylor (C a) q)
  · rw [taylor_apply,aeval_comp,map_add,aeval_X,aeval_C]
    change aeval (g - asRat K (C a) + asRat K (C a)) q = 0
    unfold q
    rw [sub_add_cancel,map_sub,map_mul,aeval_C,aeval_map_algebraMap,aeval_map_algebraMap,
      he,sub_self]
  unfold q
  rw [taylor_coeff_zero,eval_sub,eval_mul,eval_C]
  change IsUnit ((r.map C).eval (C a) - p * (s.map C).eval (C a))
  rw [eval_map_apply,eval_map_apply,hs,map_zero,mul_zero,sub_zero]
  exact (isUnit_iff_ne_zero.mpr hr).map C

end BeyondBox.CurveValuation

end

section

/-!
# Polynomial generators for subfields of a polynomial path
-/

open Polynomial IntermediateField
open scoped Classical

namespace BeyondBox.CurveValuation

variable {K : Type} [Field K] {p : K[X]} {E : IntermediateField K (RatFunc K)}

theorem nontrivial_of_polynomial (hp : 0 < p.natDegree) (he : asRat K p ∈ E) :
    E ≠ ⊥ := by
  rintro rfl
  obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp he
  have : p = C a := RatFunc.algebraMap_injective K ((asRat_C a).trans ha).symm
  simp [this] at hp

theorem simple_fraction {g x : RatFunc K} (hg : Transcendental K g)
    (h : x ∈ K⟮g⟯) :
    ∃ r s : K[X], s ≠ 0 ∧ IsCoprime r s ∧ aeval g r = x * aeval g s := by
  obtain ⟨u,hu⟩ := (RatFunc.algEquivOfTranscendental g hg).surjective ⟨x,h⟩
  have hs : aeval g u.denom ≠ 0 := fun h => hg ⟨_,u.denom_ne_zero,h⟩
  have hh := RatFunc.algEquivOfTranscendental_apply g hg u
  rw [hu] at hh
  exact ⟨u.num,u.denom,u.denom_ne_zero,u.isCoprime_num_denom,(div_eq_iff hs).mp hh.symm⟩

theorem generates_of_pole (z : RatFunc K) (a : K) :
    K⟮(z - asRat K (C a))⁻¹⟯ = K⟮z⟯ := by
  rw [asRat_C]
  apply le_antisymm
  · apply adjoin_simple_le_iff.mpr
    exact (K⟮z⟯).inv_mem (sub_mem (mem_adjoin_simple_self K z) (IntermediateField.algebraMap_mem _ a))
  apply adjoin_simple_le_iff.mpr
  have h := (K⟮(z - algebraMap K (RatFunc K) a)⁻¹⟯).inv_mem
    (mem_adjoin_simple_self K _)
  rw [inv_inv] at h
  simpa using add_mem h (IntermediateField.algebraMap_mem _ a)

theorem generator [IsAlgClosed K] (hp : 0 < p.natDegree) (he : asRat K p ∈ E) :
    ∃ q : K[X], E = K⟮asRat K q⟯ := by
  have hE := nontrivial_of_polynomial hp he
  let g := RatFunc.Luroth.generator E
  have ha : E = K⟮g⟯ := RatFunc.Luroth.eq_adjoin_generator
  obtain ⟨r,s,hs,hc,hr⟩ := simple_fraction (RatFunc.Luroth.transcendental_generator hE)
    (ha ▸ he : asRat K p ∈ K⟮g⟯)
  change aeval g r = asRat K p * aeval g s at hr
  by_cases hd : 0 < s.natDegree
  · obtain ⟨a,ha'⟩ := IsAlgClosed.exists_root s (natDegree_pos_iff_degree_pos.mp hd).ne'
    have hn : r.eval a ≠ 0 := by
      have h := aeval_ne_zero_of_isCoprime hc a
      rw [coe_aeval_eq_eval] at h
      exact h.resolve_right (not_not.mpr ha')
    obtain ⟨q,hq⟩ := pole r s hr a hn ha'
    exact ⟨q,by rw [hq,generates_of_pole]; exact ha⟩
  have hc' := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hd)
  have hs' : s.coeff 0 ≠ 0 := fun hz => hs (hc'.trans (by rw [hz,map_zero]))
  rw [hc',aeval_C,← asRat_C,← map_mul] at hr
  have hpos : 0 < r.natDegree := by
    by_contra! hz
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz),aeval_C,← asRat_C] at hr
    have hh := congrArg natDegree (RatFunc.algebraMap_injective K hr)
    rw [natDegree_mul (ne_zero_of_natDegree_gt hp) (C_ne_zero.mpr hs'),natDegree_C,
      natDegree_C] at hh
    omega
  obtain ⟨q,hq⟩ := integral_preimage hpos hr
  exact ⟨q,by rw [hq]; exact ha⟩

end BeyondBox.CurveValuation

end
