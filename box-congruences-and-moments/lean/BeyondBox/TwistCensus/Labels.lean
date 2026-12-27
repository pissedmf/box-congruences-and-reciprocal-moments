module

public import BeyondBox.TwistCensus.Bound
public import BeyondBox.TwistFrames.Roots
public import Mathlib.Logic.Encodable.Basic

/-!
# Assigning actual signed vectors to profile roots
-/

@[expose] public section

noncomputable section

open Real Finset Filter BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open scoped Classical

namespace BeyondBox.TwistCensus

variable {A B : ℤ} {n : ℕ} {P : Type} {J : Finset (Fin n)} {T : Profiles n P}
  {α X : ℝ} (L : Labels A B J T) {v : Vec} {p : P}

def label (v : Vec) := L.assign (sq A B v) (tag A B (sq A B v) v)

lemma sq_label (hv : Valid A B v) : sq A B v = T.m (label L v) :=
  (L.valid _ _ (tag_spec hv.coprime hv.split.1 hv.dvd).1).symm

lemma label_iff (hv : Valid A B v) :
    label L v = p ↔ sq A B v = T.m p ∧ L.matches p v := by
  constructor
  · intro h
    have he := (sq_label L hv).trans (congrArg T.m h)
    refine ⟨he, ?_⟩
    rw [Labels.matches, ← he]
    exact h
  · rintro ⟨he, h⟩
    rw [label, he]
    exact h

lemma labeled_root (hv : Valid A B v) (he : label L v = p) :
    IsRoot A B (T.m p) (tag A B (T.m p) v) ∧ Span (T.m p) (tag A B (T.m p) v) v := by
  rw [← ((label_iff L hv).mp he).1]
  exact tag_spec hv.coprime hv.split.1 hv.dvd

/-- Both the full twist bound and its small-twist sublevel use this same
constructor. The tag is an injective coding of the actual projective root. -/
def packing (F : Fan A B) (p : P) (S : Finset Vec) (hd : 4*A^3+27*B^2 ≠ 0)
    (ha : α ≤ 1/8) (hX : 0 < X)
    (hv : ∀ v ∈ S, Admits A B α X v ∧ label L v = p) :
    Packing S H (cost F L.C) (sqrt X) (T.m p) (T.dilation X p) (T.b p) where
  roots := ((rootSet A B (T.m p)).filter fun r => L.assign (T.m p) r = p).image Encodable.encode
  tag := fun v => Encodable.encode (tag A B (T.m p) v)
  weight := by rw [card_image_of_injective _ Encodable.encode_injective, L.weight]
  valid := by
    intro v h
    obtain ⟨h,hl⟩ := hv v h
    exact mem_image_of_mem _ (mem_filter.mpr ⟨root_mem.mpr (labeled_root L h.toValid hl).1,
      ((label_iff L h.toValid).mp hl).2⟩)
  bound := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hj
    refine root_bound F L.C _ hd ha hX (T.mpos p) ?_ ?_
    · intro v h
      obtain ⟨h,hl⟩ := hv v (mem_filter.mp h).1
      exact ⟨h, ((label_iff L h.toValid).mp hl).1⟩
    · intro v h w h'
      have span (x : Vec) (hx : x ∈ S)
          (he : Encodable.encode (tag A B (T.m p) x) = Encodable.encode r) :
          Span (T.m p) r x := by
        rw [← Encodable.encode_injective he]
        exact (labeled_root L (hv x hx).1.toValid (hv x hx).2).2
      exact span_cross (root_mem.mp (mem_filter.mp hr).1)
        (span v (mem_filter.mp h).1 (mem_filter.mp h).2)
        (span w (mem_filter.mp h').1 (mem_filter.mp h').2)

lemma linear (F : Fan A B) (hv : Valid A B v) (he : label L v = p) (i : Fin n) (hi : i ∈ J) :
    (T.good p i : ℝ)^2 ≤ cost F L.C * H v := by
  rw [← he]
  exact (L.linear _ _ hv.coprime hv.pos hv.split.1 hv.dvd i hi).trans
    (mul_le_mul_of_nonneg_right (cost_linear F L.C) (H_pos hv.reg).le)

end BeyondBox.TwistCensus
