module

public import BeyondBox.TwistCensus.Count
public import BeyondBox.TwistCensus.Labels

/-!
# A common finite envelope for moving points and the retained real window
-/

@[expose] public section

noncomputable section

open Real Finset Filter BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open scoped Classical

namespace BeyondBox.TwistCensus

variable {A B : ℤ} {n : ℕ} {P : Type} {J : Finset (Fin n)} {T : Profiles n P}
  {α X η : ℝ} (L : Labels A B J T) {p : P} {v : Vec}

/-- A radius containing both tests, so that either one can be imposed
without losses at the boundary. -/
def envelope (η X : ℝ) (p : P) :=
  (box (max (hCost A B * sqrt X) (T.dilation X p / η))).filter
    fun v => Valid A B v ∧ (D A B v : ℝ) ≤ X ∧ label L v = p

lemma of_envelope (h : v ∈ envelope L η X p) :
    Valid A B v ∧ (D A B v : ℝ) ≤ X ∧ label L v = p := (mem_filter.mp h).2

def realD (A B : ℤ) (v : Vec) : ℝ := D A B v

lemma moving_iff (hd : 4*A^3+27*B^2 ≠ 0) (ha : α ≤ 1/8) :
    v ∈ moving (envelope L η X p) (realD A B) (hh A B) α ↔
      Admits A B α X v ∧ label L v = p := by
  rw [moving, mem_filter]
  constructor
  · rintro ⟨h,ht⟩
    obtain ⟨hv,hx,hp⟩ := of_envelope L h
    exact ⟨⟨hv,hx,ht⟩,hp⟩
  · rintro ⟨h,hp⟩
    exact ⟨mem_filter.mpr ⟨mem_box ((h.cuts hd ha).1.trans (le_max_left _ _)),
      h.toValid,h.le,hp⟩,h.test⟩

lemma low_bound (hd : 4*A^3+27*B^2 ≠ 0) (ha : α ≤ 1/8)
    (h : v ∈ low (moving (envelope L η X p) (realD A B) (hh A B) α) (realD A B) η X) :
    Admits A B α (η^2*X) v ∧ label L v = p := by
  obtain ⟨h,ht⟩ := mem_filter.mp h
  obtain ⟨hv,hp⟩ := (moving_iff L hd ha).mp h
  exact ⟨⟨hv.toValid,ht,hv.test⟩,hp⟩

theorem factors (hX : 0 < X) (hv : Valid A B v) (hm : sq A B v = T.m p) :
    (η^2 * T.dilation X p^4 < (Q A B v : ℝ) ∧ (Q A B v : ℝ) ≤ T.dilation X p^4) ↔
      (η^2 * X < (D A B v : ℝ) ∧ (D A B v : ℝ) ≤ X) := by
  have h : 0 < (T.m p : ℝ) := by exact_mod_cast T.mpos p
  rw [hv.factor, hm, show T.dilation X p^4 = (T.dilation X p^2)^2 by ring,
    T.dilation_sq hX, mul_pow, Real.sq_sqrt hX.le, ← mul_assoc,
    mul_lt_mul_iff_left₀ (by positivity : 0 < (T.m p : ℝ)^2),
    mul_le_mul_iff_left₀ (by positivity : 0 < (T.m p : ℝ)^2)]

theorem real_iff (hX : 0 < X) :
    (v ∈ envelope L η X p ∧ η^2 * X < realD A B v ∧ H v ≤ T.dilation X p / η) ↔
    RealBox A B η (T.dilation X p) v ∧ sq A B v = T.m p ∧ L.matches p v := by
  constructor
  · rintro ⟨h,hd,hr⟩
    obtain ⟨hv,hx,hp⟩ := of_envelope L h
    have he := (label_iff L hv).mp hp
    have ht := (factors (η := η) hX hv he.1).mpr ⟨hd,hx⟩
    exact ⟨⟨hv.coprime,ht.1,ht.2,hr⟩,he⟩
  · rintro ⟨⟨hv,hq,hx,hr⟩,he⟩
    have hp : 0 < (Q A B v : ℝ) := lt_of_le_of_lt (by positivity) hq
    have h : Valid A B v := ⟨hv,by exact_mod_cast hp⟩
    have ht := (factors (η := η) hX h he.1).mp ⟨hq,hx⟩
    exact ⟨mem_filter.mpr ⟨mem_box (hr.trans (le_max_right _ _)),
      h,ht.2,(label_iff L h).mpr he⟩,ht.1,hr⟩

end BeyondBox.TwistCensus
