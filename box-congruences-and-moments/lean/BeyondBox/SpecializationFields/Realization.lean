module

public import BeyondBox.SpecializationFields.Closures
public import BeyondBox.SpecializationFields.Counted

/-!
# From fibre labels to unmarked specialization fields
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical Topology

namespace BeyondBox.SpecializationFields

open EmbeddedField

variable {τ κ G : Type*} [Group G] {f : τ → κ} {d : κ → ℕ} {B : ℕ} {N : Counted f d B}

/-- Connected fibre labels are precisely unmarked field classes on the image.
No field need be assigned canonically to a disconnected algebra. -/
structure Realization (N : Counted f d B) where
  asField : κ → Unmarked
  faithful : Set.InjOn asField {k | N.connected k}
  disc : ∀ k, N.connected k → classDisc (asField k) = d k

namespace Realization

variable (L : Realization N)

def occurs (E : Unmarked) : Prop := ∃ t, N.connected (f t) ∧ L.asField (f t) = E

def specializations (X : ℝ) : Finset Unmarked :=
  ((finite_at X).toFinset.image classOf).filter L.occurs

theorem mem_specializations {X : ℝ} {E : Unmarked} :
    E ∈ L.specializations X ↔ (classDisc E : ℝ) ≤ X ∧ L.occurs E := by
  rw [specializations, mem_filter]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h
    obtain ⟨K,hK,rfl⟩ := mem_image.mp h
    exact (Set.Finite.mem_toFinset _).mp hK
  intro h
  obtain ⟨K,rfl⟩ := Quotient.exists_rep E
  exact mem_image.mpr ⟨K,(Set.Finite.mem_toFinset _).mpr h,rfl⟩

theorem image_eq (hb : 0 < B) {X : ℝ} (hx : 1 ≤ X) :
    (N.fields X).image L.asField = L.specializations X := by
  ext E
  rw [mem_image,mem_specializations]
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨hc,hd,t,rfl⟩ := (N.mem_fields hb hx k).mp hk
    rw [L.disc _ hc]
    exact ⟨hd,t,hc,rfl⟩
  rintro ⟨hd,t,hc,rfl⟩
  rw [L.disc _ hc] at hd
  exact ⟨f t,(N.mem_fields hb hx _).mpr ⟨hc,hd,t,rfl⟩,rfl⟩

theorem exact_count (hb : 0 < B) {X : ℝ} (hx : 1 ≤ X) :
    (L.specializations X).card = (N.fields X).card := by
  rw [← L.image_eq hb hx]
  apply card_image_of_injOn
  exact L.faithful.mono fun k hk => ((N.mem_fields hb hx k).mp hk).1

variable {a c e b : ℝ}

theorem expansion (hb : 0 < B) (hs : Expansion (fun X => (N.fields X).card) c a e) :
    Expansion (fun X => (L.specializations X).card) c a e := by
  apply Upper.mono hs
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hx
  rw [L.exact_count hb hx]

def Regular (G : Type*) [Group G] : Prop :=
  ∀ k, N.connected k → ∃ E, HasGroup G E ∧ E.classOf = L.asField k

variable {L}

theorem Regular.subset (h : L.Regular G) (X : ℝ) :
    L.specializations X ⊆ (gFields G X).image classOf := by
  intro u hu
  obtain ⟨hd,t,hc,rfl⟩ := L.mem_specializations.mp hu
  obtain ⟨E,hE,he⟩ := h (f t) hc
  rw [← he] at hd
  exact mem_image.mpr ⟨E,mem_gFields.mpr ⟨hd,hE⟩,he⟩

theorem Regular.denominator (h : L.Regular G)
    (hs : Expansion (fun X => (L.specializations X).card) c a e)
    (hc : 0 < c) (he : e < a) : Lower (total G) a := by
  apply lower_genus hc hs he
  apply Eventually.of_forall
  intro X
  rw [← unmarked_total]
  exact Nat.cast_le.mpr (card_le_card (h.subset X))

theorem Regular.exists_field (h : L.Regular G)
    (hs : Expansion (fun X => (L.specializations X).card) c a e)
    (hc : 0 < c) (he : e < a) : ∃ E, HasGroup G E := by
  obtain ⟨C,hC,ht⟩ := h.denominator hs hc he
  obtain ⟨X,hX,hp⟩ := (ht.and (eventually_gt_atTop (0 : ℝ))).exists
  have hpos : 0 < total G X := lt_of_lt_of_le (by positivity) hX
  obtain ⟨E,hE⟩ := card_pos.mp (Nat.cast_pos.mp hpos : 0 < (gFields G X).card)
  exact ⟨E,(mem_gFields.mp hE).2⟩

/-- Power-saving density zero among all G-extensions ordered by their own
absolute field discriminant, with the denominator hypotheses visible. -/
def Negligible (L : Realization N) (G : Type*) [Group G] (δ : ℝ) : Prop :=
  0 < δ ∧ Upper (fun X => (L.specializations X).card / total G X) (-δ) ∧
    Tendsto (fun X => (L.specializations X).card / total G X) atTop (𝓝 0)

theorem negligible (hs : Expansion (fun X => (L.specializations X).card) c a e)
    (hc : 0 < c) (he : e < a) (hg : Lower (total G) b) (hb : a < b) :
    L.Negligible G (b-a) :=
  ⟨sub_pos.mpr hb, proportion hc.le hs he.le hg hb⟩

end Realization

end BeyondBox.SpecializationFields
