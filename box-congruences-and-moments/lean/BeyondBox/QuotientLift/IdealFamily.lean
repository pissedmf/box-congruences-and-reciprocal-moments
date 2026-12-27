module

public import BeyondBox.QuotientLift.IdealData

/-!
# Building all orbit families from local Frobenius and inertia data
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open NumberField IsDedekindDomain Filter Topology

variable {G J I Γ U : Type*} [Group G] [Group J] [Group Γ]
variable {D : Coordinates G J I} {q : Γ →* J} [TopologicalSpace Γ]
variable {K : U → Type} [∀ u, Field (K u)] [∀ u, NumberField (K u)]
variable {C : D.Chart q U} {L : Arithmetic D.π q}

lemma extend_open {H : Subgroup Γ} {ρ : H →* FivePerm} (hc : OpenKernel ρ) :
    OpenKernel (fun s : Γ ↦ if h : s ∈ H then ρ ⟨s,h⟩ else 1) := by
  obtain ⟨S,hS,hi⟩ := (mem_nhds_subtype (H : Set Γ) (1 : H) (ρ.ker : Set H)).mp hc
  apply Filter.mem_of_superset (show S ∈ 𝓝 (1 : Γ) from hS)
  intro s hs
  change (if h : s ∈ H then ρ ⟨s,h⟩ else 1) = 1
  split
  · next h => exact hi (show (⟨s,h⟩ : H) ∈ Subtype.val ⁻¹' S from hs)
  · rfl

namespace Places

variable (T : Places C L K)

def values : Valuations C T.Choice (fun u x ↦ (T.choose u x).ρ) where
  Place u := HeightOneSpectrum (𝓞 (K u))
  v _ x v := multiplicity v.asIdeal x.val
  ext u x y h := Subtype.ext (ideal_ext (T.choose u x).nz (T.choose u y).nz h)
  bad u v := v ∈ T.bad u
  fixed u v h x y := ((T.choose u x).fixed v h).trans ((T.choose u y).fixed v h).symm
  sq u v h x := valuation_le_one v ((T.choose u x).clean v h)
  inertia := T.inertia
  support u v h x := (valuation_pos (T.choose u x).nz v).trans ((T.choose u x).ram v h)

/-- Independent choices at all ideals. The comparison of inertia at the
absolute and stabilizer levels uses only conjugacy, so auxiliary choices
of local embeddings have no effect. -/
def family : Families C L T.Choice where
  norm _ x := Ideal.absNorm x.val
  positive u x := Nat.pos_of_ne_zero (fun h ↦ (T.choose u x).nz (Ideal.absNorm_eq_zero_iff.mp h))
  ρ u x := (T.choose u x).ρ
  sign u x := (T.choose u x).sign
  cont u x := extend_open (T.choose u x).cont
  values := T.values
  tests := by
    intro j n hn
    obtain ⟨s,hs,ht⟩ := T.split j n hn
    refine ⟨s,hs,fun i x ↦ ?_⟩
    let A := T.choose (C.index i) x
    obtain ⟨a,ha⟩ := A.ρ.map_isConj (ht i)
    have h := (SemiconjBy.orderOf_eq _ ha).trans (A.test j n hn i rfl)
    exact ⟨fun e ↦ h.trans (ite_eq_left e),
      fun e ↦ orderOf_eq_one_iff.mp (h.trans (ite_eq_right e))⟩
  inertia := by
    intro p hp hb s hs i x
    obtain ⟨v,hv,hd,ht⟩ := T.above p hp hb i
    obtain ⟨t,ht,he⟩ := ht s hs
    let A := T.choose (C.index i) x
    obtain ⟨a,ha⟩ := A.ρ.map_isConj he
    refine ⟨(ha.pow_right 2).eq_one_iff.mpr (A.two v hv t ht), fun h ↦ ?_⟩
    have hdiv := (A.ram v hv).mpr ⟨t,ht,fun h' ↦ h (ha.eq_one_iff.mpr h')⟩
    exact hd.trans (map_dvd Ideal.absNorm hdiv)

end Places
end BeyondBox.QuotientLift
