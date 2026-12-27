module

public import BeyondBox.SupportModels.Base

/-!
# Tuple opens as a filter on arithmetic specializations
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights


variable {Ω R : Type*} [CommRing R] [IsDomain R]

/-- A generic condition holds after avoiding one fixed hypersurface at sufficiently
large selected indices. The filter may be improper until sampling is applied. -/
def onChart (idx : Ω → ℕ) (read : Ω → R →+* ℚ) (bound : Ω → Prop) : Filter Ω where
  sets := {s | ∃ a : R, a ≠ 0 ∧ ∀ᶠ i in U, ∀ z, idx z = i → bound z → read z a ≠ 0 → z ∈ s}
  univ_sets := ⟨1,one_ne_zero,Eventually.of_forall fun _ _ _ _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨a,ha,h⟩ hst
    exact ⟨a,ha,h.mono fun i hi z hz hb hu => hst (hi z hz hb hu)⟩
  inter_sets := by
    rintro s t ⟨a,ha,h⟩ ⟨b,hb,k⟩
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    filter_upwards [h,k] with i hi ki z hz hl hu
    rw [map_mul,mul_ne_zero_iff] at hu
    exact ⟨hi z hz hl hu.1,ki z hz hl hu.2⟩

variable {I κ L : Type*} [Fintype I] [Fintype κ] {S : Scale} {V : Fibre S I} {r : ℕ}
  {T : Tests I κ L} {D : Families.Patch V} {G : Relative.Chart D r T}
  {O : G.Y.datum.Point → Prop}

namespace Sampling

variable (A : G.Lifts O) (bound : Site A.Q → Prop)

theorem small_site (Q : LocalHeights.Chart V r T) : Small.{0} (Site Q) := by
  let : Small.{0} I := small_of_injective (Fintype.equivFin I).injective
  let : Small.{0} κ := small_of_injective (Fintype.equivFin κ).injective
  let f (s : Site Q) := (s.i,s.p,s.x,s.c)
  apply small_of_injective (f := f)
  rintro ⟨i,p,x,c,hi,ha⟩ ⟨j,q,y,d,hj,hb⟩ he
  simp only [f,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl,rfl⟩ := he
  rfl

abbrev Space : Type := by
  let : Small.{0} (Site A.Q) := small_site A.Q
  exact Shrink.{0} (Site A.Q)

def view : Space A ≃ Site A.Q := by
  let : Small.{0} (Site A.Q) := small_site A.Q
  exact (equivShrink (Site A.Q)).symm

def idx (z : Space A) := (view A z).i

def read (z : Space A) := (A.u (view A z)).val

def point (z : Space A) := G.B.point (A.u (view A z))

def along : Filter (Space A) := onChart (idx A) (read A) (bound ∘ view A)

theorem large : Tendsto (idx A) (along A bound) U := by
  intro s hs
  exact ⟨1,one_ne_zero,(show ∀ᶠ i in U, i ∈ s from hs).mono
    fun _ hi z hz _ _ => show idx A z ∈ s from hz.symm ▸ hi⟩

theorem valid : ∀ᶠ z in along A bound, bound (view A z) :=
  ⟨1,one_ne_zero,Eventually.of_forall fun _ _ _ h _ => h⟩

theorem avoids {a : G.M.R} (ha : a ≠ 0) : ∀ᶠ z in along A bound, read A z a ≠ 0 :=
  ⟨a,ha,Eventually.of_forall fun _ _ _ _ h => h⟩

theorem general : Tendsto (point A) (along A bound) G.Y.datum.generic := by
  intro s hs
  obtain ⟨a,ha,hu⟩ := G.B.generic (show ∀ᶠ y in G.Y.datum.generic, y ∈ s from hs)
  change ∀ᶠ z in along A bound, point A z ∈ s
  filter_upwards [avoids A bound ha] with z hz
  obtain ⟨_,h⟩ := hu _ hz
  exact h

/-- Lower an arbitrary eventual condition to one principal open on the relative
power. Its equation may depend on that condition. The smooth chart stays fixed. -/
theorem realize {P : Space A → Prop} (h : ∀ᶠ z in along A bound, P z) :
    ∃ W : Opens V (Fin r) κ, ∀ᶠ i in U, ∀ p x c, Admissible W T i p x c →
      (∀ z : Site A.Q, z.i = i → z.p = p → z.x = x → z.c = c → bound z) →
      ∃ z, idx A z = i ∧ P z := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨f,hf,he⟩ := G.M.test a ha
  let W := A.Q.W
  have ht : Families.survives V (MvPolynomial.map S.reduce (W.tuple * f)) := by
    rw [map_mul]
    exact Families.product V W.tuple_ne hf
  refine ⟨⟨W.chart,W.tuple*f,W.chart_ne,ht⟩,?_⟩
  filter_upwards [h,A.Q.large] with i hi hi' p x c hx hb
  have hu := hx.openSet
  change atTuple (Support.specialize (W.tuple*f) i) x c ≠ 0 at hu
  rw [Support.specialize,map_mul,atTuple,map_mul,mul_ne_zero_iff] at hu
  let z : Site A.Q := ⟨i,p,x,c,hi',⟨hx.prime,hx.onFibre,hx.distinct,hx.same,
    hx.chart,hx.tests,hu.1⟩⟩
  refine ⟨(view A).symm z,by simp [idx,z],hi _ (by simp [idx,z]) ?_ ?_⟩
  · rw [Function.comp_apply,Equiv.apply_symm_apply]
    exact hb z rfl rfl rfl rfl
  rw [read,Equiv.apply_symm_apply]
  exact he i x c _ (A.coordinates z) hu.2

end Sampling

end BeyondBox.SupportModels
