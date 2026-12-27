module

public import BeyondBox.BranchFactors.Residues
public import BeyondBox.BranchFactors.GoodIntegral
public import BeyondBox.BranchFactors.LocalMass
public import BeyondBox.BranchFactors.Places

/-!
# Primitive projective cylinders and their nested lift towers
-/

@[expose] public section

noncomputable section

section

open Finset MeasureTheory
open scoped Classical

namespace BeyondBox.BranchFactors

open scoped Function
variable {p : ℕ} [hp : Fact p.Prime]

def primitive (p : ℕ) [Fact p.Prime] :=
  (reducePair p 1 ⁻¹' {(0 : ZMod (p^1) × ZMod (p^1))})ᶜ

def cylinder (p n : ℕ) [Fact p.Prime] (a : ZMod (p^(n+1))) (vertical : Bool) :=
  reducePair p (n+1) ⁻¹' (unitLine a vertical : Set _)

theorem unit_reduce {x : ℤ_[p]} {n : ℕ}
    (h : IsUnit (PadicInt.toZModPow (n+1) x)) : PadicInt.toZModPow 1 x ≠ 0 := by
  let π : ZMod (p^(n+1)) →+* ZMod (p^1) :=
    ZMod.castHom (pow_dvd_pow p (show 1 ≤ n+1 by omega)) _
  have hh := h.map π
  have he : π (PadicInt.toZModPow (n+1) x) = PadicInt.toZModPow 1 x :=
    DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow _ _ (by omega)) x
  rw [he] at hh
  have : Fact (1 < p^1) := ⟨by simpa using hp.out.one_lt⟩
  exact hh.ne_zero

theorem cylinder_primitive (n : ℕ) (a : ZMod (p^(n+1))) (v : Bool) :
    cylinder p n a v ⊆ primitive p := by
  intro x hx h
  obtain ⟨u,_,hu⟩ := mem_image.mp hx
  change (PadicInt.toZModPow 1 x.1,PadicInt.toZModPow 1 x.2) = (0,0) at h
  have hz := Prod.mk.inj h
  cases v
  · have he : (u:ZMod (p^(n+1))) = PadicInt.toZModPow (n+1) x.1 :=
      congrArg Prod.fst hu
    exact unit_reduce (n := n) (by rw [← he]; exact u.isUnit) hz.1
  · have he : (u:ZMod (p^(n+1))) = PadicInt.toZModPow (n+1) x.2 :=
      congrArg Prod.snd hu
    exact unit_reduce (n := n) (by rw [← he]; exact u.isUnit) hz.2

variable [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure (ℤ_[p] × ℤ_[p])) [IsProbabilityMeasure μ] [Measure.IsAddLeftInvariant μ]

theorem primitive_volume :
    μ.real (primitive p) = 1 - (p:ℝ)^(-2:ℝ) := by
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have h := quotient_mass μ (reducePair p 1) (reducePair_surj _) (reducePair_measurable _) {0}
  rw [Finset.coe_singleton,card_singleton,Fintype.card_prod,ZMod.card,Nat.cast_mul,
    Nat.cast_pow,pow_one (p:ℝ),Nat.cast_one,one_div,← sq] at h
  rw [primitive,probReal_compl_eq_one_sub (reducePair_measurable _ _),h,
    Real.rpow_neg hp'.le,Real.rpow_two]

theorem cylinder_measurable (n : ℕ) (a : ZMod (p^(n+1))) (v : Bool) :
    MeasurableSet (cylinder p n a v) := by
  rw [cylinder,← Finset.set_biUnion_preimage_singleton]
  exact Finset.measurableSet_biUnion _ fun x _ => reducePair_measurable _ _

theorem cylinder_mass (n : ℕ) (a : ZMod (p^(n+1))) (v : Bool) :
    (μ.restrict (primitive p)).real (cylinder p n a v) = atLeast (p:ℝ) (n+1) := by
  rw [measureReal_restrict_apply (cylinder_measurable _ _ _),
    Set.inter_eq_self_of_subset_left (cylinder_primitive _ _ _)]
  exact projective_mass μ n a v

/-- In the good-prime input the primitive lifts on each orbit are disjoint
and nested. No mass formula for the union is assumed. -/
structure LiftLines (p : ℕ) [Fact p.Prime] (ι : Type*) (roots : ι → ℕ) where
  residue : ∀ i (n : ℕ), Fin (roots i) → ZMod (p^(n+2))
  vertical : ∀ i, Fin (roots i) → Bool
  distinct : ∀ i n, Pairwise (Disjoint on fun j =>
    cylinder p (n+1) (residue i n j) (vertical i j))
  decreasing : ∀ i j, Antitone fun n =>
    cylinder p (n+1) (residue i n j) (vertical i j)
  separated : ∀ i i', i ≠ i' → ∀ j j',
    Disjoint (cylinder p 1 (residue i 0 j) (vertical i j))
      (cylinder p 1 (residue i' 0 j') (vertical i' j'))

variable {ι : Type*} [Fintype ι] {roots : ι → ℕ}

def LiftLines.towers (D : LiftLines p ι roots) :
    Towers (μ.restrict (primitive p)) (p:ℝ) roots where
  set i n := ⋃ j, cylinder p (n+1) (D.residue i n j) (D.vertical i j)
  measurable := fun i n => MeasurableSet.iUnion fun _ => cylinder_measurable _ _ _
  mass := by
    intro i n
    let F := fun j => cylinder p (n+1) (D.residue i n j) (D.vertical i j)
    have he : (⋃ j, F j) = ⋃ j ∈ univ, F j := by simp
    rw [he,measureReal_biUnion_finset ((D.distinct i n).set_pairwise _)
      (fun j _ => cylinder_measurable _ _ _)]
    simp only [cylinder_mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  nested := fun i _ _ h => Set.iUnion_mono fun j => D.decreasing i j h
  disjoint := by
    intro i j h
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu⟩ := Set.mem_iUnion.mp hx
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hy
    exact Set.disjoint_left.mp (D.separated i j h u v) hu hv

end BeyondBox.BranchFactors

end

/-!
## A fixed-prime model on the actual primitive domain
-/

section

open Finset MeasureTheory Real
open scoped Classical

namespace BeyondBox.BranchFactors

variable {p : ℕ} [hp : Fact p.Prime]

theorem primitive_unit {v : ℤ_[p] × ℤ_[p]} (h : v ∈ primitive p) :
    IsUnit v.1 ∨ IsUnit v.2 := by
  have hz : ∀ x : ℤ_[p], ¬IsUnit x → PadicInt.toZModPow 1 x = 0 := by
    intro x hx
    rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,pow_one,
      ← PadicInt.norm_lt_one_iff_dvd,← PadicInt.not_isUnit_iff]
    exact hx
  by_contra! h'
  exact h (Prod.ext (hz v.1 h'.1) (hz v.2 h'.2))

variable [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]

theorem valuation_measurable : Measurable (fun x : ℤ_[p] => x.valuation) := by
  apply measurable_to_countable'
  intro n
  have he : (fun x : ℤ_[p] => x.valuation) ⁻¹' {n} =
      {x : ℤ_[p] | x = 0 ∧ n = 0} ∪ {x : ℤ_[p] | ‖x‖ = radius p n} := by
    ext x
    change x.valuation = n ↔ x = 0 ∧ n = 0 ∨ ‖x‖ = radius p n
    by_cases hx : x = 0
    · subst x
      simp [eq_comm,(radius_pos (p := p) n).ne]
    · have h₁ : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
      rw [or_iff_right (fun h => hx h.1),PadicInt.norm_eq_zpow_neg_valuation hx,radius]
      exact ⟨fun h => by rw [h],fun h => by
        have := (zpow_right_strictMono₀ h₁).injective h
        omega⟩
  rw [he]
  apply MeasurableSet.union
  · by_cases h : n = 0
    · simp [h]
    · simp [h]
  · exact measurable_norm (measurableSet_singleton _)

variable (μ : Measure (ℤ_[p] × ℤ_[p])) [IsProbabilityMeasure μ] [Measure.IsAddLeftInvariant μ]

theorem primitive_nonzero : NeZero (μ.restrict (primitive p)) := by
  have hv := primitive_volume μ
  have h₁ : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h₂ := rpow_lt_one_of_one_lt_of_neg h₁ (by norm_num : (-2:ℝ) < 0)
  constructor
  intro h
  rw [← measureReal_restrict_apply_univ,h] at hv
  have he : (0:ℝ) = 1 - (p:ℝ)^(-2:ℝ) := by simpa using hv
  linarith

namespace LocalForm

variable (A : LocalForm p)

theorem primitive_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (μ.restrict (primitive p)).real {x | n ≤ (A.F x).valuation} ≤ C * (p:ℝ)^(-(n:ℝ)) := by
  obtain ⟨C,hc,h⟩ := A.mass μ
  refine ⟨C,hc,fun n => ?_⟩
  have hm : MeasurableSet (primitive p) := (reducePair_measurable _ _).compl
  rw [measureReal_restrict_apply' hm]
  refine (measureReal_mono ?_).trans (h n)
  rintro x ⟨hx,hu⟩
  refine ⟨primitive_unit hu,?_⟩
  by_cases hn : A.F x = 0
  · rw [hn,norm_zero]
    exact (radius_pos _).le
  · exact ((A.F x).norm_le_pow_iff_le_valuation hn n).mpr hx

/-- It suffices to supply the two measurable valuations and the elementary
weight inequality. Values on the branch locus may be set to zero there. -/
def model (m : ℕ) (hf : Measurable A.F) (v d : ℤ_[p] × ℤ_[p] → ℕ)
    (hv : Measurable v) (hd : Measurable d) (hl : ∀ x, v x ≤ m * (A.F x).valuation) :
    Place ⟨p,hp.out⟩ m where
  Base := ℤ_[p] × ℤ_[p]
  measurable := inferInstance
  μ := μ.restrict (primitive p)
  finite := inferInstance
  nonzero := primitive_nonzero μ
  depth := fun x => (A.F x).valuation
  discriminant := d
  degree := v
  majorant := hl
  depth_meas := valuation_measurable.comp hf
  growth := (A.primitive_tail μ).choose
  tail := (A.primitive_tail μ).choose_spec.2
  measurableWeight := by
    intro w
    let g := fun a : ℕ × ℕ => (p:ℝ) ^ (w * ((a.1:ℝ)-a.2))
    exact ((measurable_of_countable g).comp (hv.prodMk hd)).aestronglyMeasurable

end LocalForm

end BeyondBox.BranchFactors

end

/-!
## Measurable valuation majorants for the product of branch forms
-/

section

open Finset MeasureTheory
open scoped Classical

namespace BeyondBox.BranchFactors

variable {p : ℕ} [Fact p.Prime] {ι : Type*}

theorem valuation_prod (S : Finset ι) (f : ι → ℤ_[p]) (h : ∏ i ∈ S, f i ≠ 0) :
    (∏ i ∈ S, f i).valuation = ∑ i ∈ S, (f i).valuation := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [prod_insert hi] at h ⊢
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
    rw [PadicInt.valuation_mul h₁ h₂,ih h₂,sum_insert hi]

variable [Fintype ι] {m B : ℕ}

theorem BranchData.padic_majorant (A : BranchData ι m B) (f : ι → ℤ_[p]) :
    (∏ i, f i ^ (A.cycle i).index).valuation ≤ m * (∏ i, f i).valuation := by
  by_cases hf : ∏ i, f i = 0
  · obtain ⟨i,hi,hz⟩ := prod_eq_zero_iff.mp hf
    rw [prod_eq_zero hi (by rw [hz,zero_pow (A.cycle i).index_pos.ne']),
      PadicInt.valuation_zero]
    exact Nat.zero_le _
  · have hg : ∏ i, f i ^ (A.cycle i).index ≠ 0 :=
      prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (prod_ne_zero_iff.mp hf i hi)
    rw [valuation_prod _ _ hg,valuation_prod _ _ hf,mul_sum]
    exact sum_le_sum fun i _ => by
      rw [PadicInt.valuation_pow]
      exact Nat.mul_le_mul_right _ (A.cycle i).index_lt.le

end BeyondBox.BranchFactors

end
