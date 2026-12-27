module

public import BeyondBox.TwistRank.Short
public import BeyondBox.TwistRank.Membership
public import BeyondBox.TwistKummer.Support

/-!
# Transferring Kummer support to the distinct signed twist count
-/

@[expose] public section

noncomputable section

open Finset Filter Asymptotics BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.TwistRank

open BeyondBox.GranvilleTwists

variable {E K A : Type*} [AddCommGroup E] {n : ℕ} {pos : Bool} {c : ℝ}
  {H : Heights E} {f : Cubic}

def Heights.evaluation (H : Heights E) (f : Cubic) : TwistKummer.Evaluation E :=
  ⟨(H.short f).point,(H.short f).odd⟩

abbrev shortPoints (f : Cubic) (n : ℕ) :=
  TwistKummer.Points (TwistKummer.cubic f.shortA f.shortB) (Fin n)

def bounded (H : Heights E) (f : Cubic) (pos : Bool) (c X : ℝ)
    (p : shortPoints f n) : Prop :=
  TwistKummer.Valid (H.evaluation f) pos p ∧
    ∀ i, (H.short f).canonical p.d (p.x i) (p.y i) ≤ c * Real.log X

theorem short_witness {X : ℝ} {d : ℤ} (hd : d ∈ twists H f (n+1) pos c X) :
    ∃ p : shortPoints f n, p.d = d ∧ bounded H f pos c X p := by
  obtain ⟨_,x,y,hs,hpos,he,hn,hi,hh⟩ := mem_twists.mp hd
  let e := finSuccEquiv n
  let p : shortPoints f n :=
    { d := d
      x := fun i => f.shortX (x (e.symm i))
      y := fun i => 27*y (e.symm i)
      squarefree := hs
      on_twist := fun i => f.short_identity (he _)
      nz := fun i => mul_ne_zero (by norm_num) (hn _) }
  refine ⟨p,rfl,⟨?_,hpos⟩,?_⟩
  · intro a k hk hsum
    apply independent_transport hi e a k hk
    simpa only [p,Heights.evaluation,Heights.short_point] using hsum
  · intro i
    simpa only [p,Heights.short_height] using hh (e.symm i)

abbrev families (H : Heights E) (f : Cubic) (n : ℕ) (pos : Bool) :=
  TwistKummer.Admissible (H.evaluation f) (TwistKummer.cubic f.shortA f.shortB) (Fin n) pos

abbrev values (f : Cubic) (n : ℕ) :=
  TwistKummer.ChartValue (TwistKummer.cubic f.shortA f.shortB) (Fin n)

/-- The fixed changes of parameter and of Weierstrass coordinates.
Poles and points removed in changing charts need only be finite for each
individual family. -/
structure Transport (H : Heights E) (c : ℝ) (L : Atlas (Model f (n+1) pos) K A ℤ (n+1)) where
  encode : families H f n pos → Model f (n+1) pos
  source : families H f n pos → values f n → A
  bad : families H f n pos → Finset (values f n)
  label : ∀ (t : families H f n pos) (v : values f n), v ∈ t.val.chart → v ∉ bad t →
    (L.chart (L.key (encode t))).twist (source t v) = kernel v.F
  tests : ∀ (t : families H f n pos) (v : values f n), v ∈ t.val.chart → v ∉ bad t → ∀ (p : shortPoints f n) X,
    v.Specializes p → |(p.d : ℝ)| ≤ X → bounded H f pos c X p →
      source t v ∈ L.test (encode t) X

theorem Transport.support {pairs : Datum → Prop} [NeZero n]
    {L : Atlas (Model f (n+1) pos) K A ℤ (n+1)}
    (T : Transport H c L)
    (G : TwistKummer.Geometry pairs f.shortA f.shortB (Fin n) (H.evaluation f))
    (hv : Truncated pairs) (hc : 0 < c)
    (hh : TwistKummer.HeightComparison f.shortA f.shortB (H.short f).canonical) :
    TwistKummer.Supported (twists H f (n+1) pos c) L.images := by
  let R := twists H f (n+1) pos c
  have witness (X : ℝ) (d : ↥(R X)) := short_witness (H := H) (f := f)
    (n := n) (pos := pos) (c := c) (X := X) d.property
  choose pick hpick hgood using witness
  let P (X : ℝ) := (R X).attach.image (pick X)
  have inP (X : ℝ) (p : shortPoints f n) (hp : p ∈ P X) :
      p.d ∈ R X ∧ bounded H f pos c X p := by
    obtain ⟨d,_,rfl⟩ := mem_image.mp hp
    exact ⟨(hpick X d).symm ▸ d.property, hgood X d⟩
  have ht : TwistKummer.Tests (H.evaluation f) pos (H.short f).canonical c P :=
    Eventually.of_forall fun X p hp => (inP X p hp).2
  intro ε hε
  obtain ⟨s,hs⟩ := TwistKummer.support_twists G hv hc hh ht ε hε
  let B := s.biUnion fun t => (T.bad t).image (fun v => kernel v.F)
  refine ⟨s.image T.encode, ?_⟩
  refine IsBigO.trans (IsBigO.of_norm_le ?_) (hs.add (saved_const hε (#B : ℝ)).bound)
  intro X
  rw [Real.norm_eq_abs,Nat.abs_cast,← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro d hd
  obtain ⟨hd,hne⟩ := label_difference.mp hd
  by_cases hb : d ∈ B
  · exact mem_union_right _ hb
  apply mem_union_left
  refine label_difference.mpr ⟨?_,?_⟩
  · let z : ↥(R X) := ⟨d,hd⟩
    exact mem_image.mpr ⟨pick X z,mem_image_of_mem _ (mem_attach _ z),hpick X z⟩
  intro hm
  obtain ⟨t,ht,hm⟩ := label_join.mp hm
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  obtain ⟨hp,v,hv',hsp⟩ := mem_filter.mp hp
  have hn : v ∉ T.bad t := fun h => hb
    (mem_biUnion.mpr ⟨t,ht,mem_image.mpr ⟨v,h,hsp.1.symm⟩⟩)
  obtain ⟨hd,hp'⟩ := inP X p hp
  exact hne (label_join.mpr ⟨T.encode t, mem_image_of_mem _ ht,
    label_image.mpr ⟨T.source t v, T.tests t v hv' hn p X hsp
      (mem_twists.mp hd).1 hp', (T.label t v hv' hn).trans hsp.1.symm⟩⟩)

end BeyondBox.TwistRank
