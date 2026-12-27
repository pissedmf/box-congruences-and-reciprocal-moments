module

public import BeyondBox.Targets.Character

/-!
# Small representatives on a modular ray
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.AdjacentWeights

variable {q H K : ℕ} {x : ZMod q} {b p r : ℕ × ℕ}

/-- Positive solutions of a single linear congruence, ordered by denominator. -/
def hits (x : ZMod q) (H K : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 H ×ˢ Icc 1 K).filter fun p => x * p.1 = (p.2 : ZMod q)

theorem mem_hits : p ∈ hits x H K ↔
    (1 ≤ p.1 ∧ p.1 ≤ H) ∧ (1 ≤ p.2 ∧ p.2 ≤ K) ∧ x * p.1 = (p.2 : ZMod q) := by
  simp [hits, and_assoc]

def onRay (b p : ℕ × ℕ) : Prop := b.1 * p.2 = p.1 * b.2

theorem small_aligned (h : H * K < q) (hp : p ∈ hits x H K) (hr : r ∈ hits x H K) :
    onRay p r := by
  obtain ⟨h₁,h₂,e⟩ := mem_hits.mp hp
  obtain ⟨h₃,h₄,f⟩ := mem_hits.mp hr
  have hc : ((p.1 * r.2 : ℕ) : ZMod q) = ((r.1 * p.2 : ℕ) : ZMod q) := by
    rw [Nat.cast_mul, Nat.cast_mul, ← e, ← f]
    ring
  simpa only [ZMod.val_natCast_of_lt ((Nat.mul_le_mul h₁.2 h₄.2).trans_lt h),
    ZMod.val_natCast_of_lt ((Nat.mul_le_mul h₃.2 h₂.2).trans_lt h), onRay]
    using congrArg ZMod.val hc

private theorem parallel (hb : 0 < b.1) (hp : onRay b p) (hr : onRay b r) :
    onRay p r := by
  unfold onRay at *
  apply Nat.eq_of_mul_eq_mul_left hb
  calc
    _ = p.1 * (b.1 * r.2) := by ring
    _ = r.1 * (b.1 * p.2) := by rw [hr,hp]; ring
    _ = _ := by ring

private theorem difference (hb : b ∈ hits x H K)
    (hp : p ∈ hits x H K) (hr : r ∈ hits x H K)
    (ep : onRay b p) (er : onRay b r) (h : p.1 < r.1) :
    (r.1 - p.1,r.2 - p.2) ∈ hits x H K ∧ onRay b (r.1 - p.1,r.2 - p.2) := by
  have lt : p.2 < r.2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := b.1)
    rw [show b.1 * p.2 = _ from ep, show b.1 * r.2 = _ from er]
    exact Nat.mul_lt_mul_of_pos_right h (mem_hits.mp hb).2.1.1
  obtain ⟨-, -, e⟩ := mem_hits.mp hp
  obtain ⟨h₁, h₂, f⟩ := mem_hits.mp hr
  refine ⟨mem_hits.mpr ⟨⟨Nat.sub_pos_of_lt h,(Nat.sub_le _ _).trans h₁.2⟩,
    ⟨Nat.sub_pos_of_lt lt,(Nat.sub_le _ _).trans h₂.2⟩,?_⟩,?_⟩
  · dsimp
    rw [Nat.cast_sub h.le, Nat.cast_sub lt.le, mul_sub, e, f]
  · unfold onRay at *
    dsimp
    rw [Nat.mul_sub, Nat.sub_mul, ep, er]

/-- A nonempty collection of aligned hits forces an actual hit in both
contracted intervals, even if the collection omitted the first multiple. -/
theorem first_hit (s : Finset (ℕ × ℕ)) (hs : s ⊆ hits x H K) (hne : s.Nonempty)
    (hal : ∀ p ∈ s, ∀ r ∈ s, onRay p r) :
    ∃ p ∈ hits x H K, s.card * p.1 ≤ H ∧ s.card * p.2 ≤ K := by
  obtain ⟨b,hb⟩ := hne
  let t := (hits x H K).filter (onRay b)
  have st : s ⊆ t := fun r hr => mem_filter.mpr ⟨hs hr,hal b hb r hr⟩
  obtain ⟨p,hp,hmin⟩ := exists_min_image t Prod.fst ⟨b,st hb⟩
  obtain ⟨hp,ep⟩ := mem_filter.mp hp
  have hp₁ : 0 < p.1 := (mem_hits.mp hp).1.1
  have hp₂ : 0 < p.2 := (mem_hits.mp hp).2.1.1
  have hb₁ : 0 < b.1 := (mem_hits.mp (hs hb)).1.1
  let f := fun r : ℕ × ℕ => r.1 / p.1
  have inc (r) (hr : r ∈ s) (v) (hv : v ∈ s) (h : r.1 < v.1) : f r < f v := by
    have hd := difference (hs hb) (hs hr) (hs hv) (hal b hb r hr) (hal b hb v hv) h
    have hm : p.1 ≤ v.1 - r.1 := hmin _ (mem_filter.mpr hd)
    have ht := Nat.div_le_div_right (c := p.1) (show r.1 + p.1 ≤ v.1 by omega)
    rw [Nat.add_div_right _ hp₁] at ht
    exact ht
  have inj : Set.InjOn f ↑s := by
    intro r hr v hv h
    rcases lt_trichotomy r.1 v.1 with h₁|h₁|h₁
    · exact ((inc r hr v hv h₁).ne h).elim
    · refine Prod.ext h₁ (Nat.eq_of_mul_eq_mul_left hb₁ ?_)
      have e := hal b hb r hr
      have e' := hal b hb v hv
      unfold onRay at e e'
      rw [e,e',h₁]
    exact ((inc v hv r hr h₁).ne h.symm).elim
  have bound (M : ℕ) (h : ∀ r ∈ s, f r ≤ M) : s.card ≤ M := by
    have hm : Set.MapsTo f ↑s ↑(Icc 1 M) := by
      intro r hr
      exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hp₁).mpr
        (by rw [one_mul]; exact hmin r (st hr)),h r hr⟩
    simpa using card_le_card_of_injOn f hm inj
  refine ⟨p,hp,(Nat.le_div_iff_mul_le hp₁).mp (bound _ ?_),
    (Nat.le_div_iff_mul_le hp₂).mp (bound _ ?_)⟩
  · exact fun r hr => Nat.div_le_div_right (mem_hits.mp (hs hr)).1.2
  intro r hr
  apply (Nat.le_div_iff_mul_le hp₂).mpr
  apply le_trans _ (mem_hits.mp (hs hr)).2.1.2
  apply Nat.le_of_mul_le_mul_left _ hp₁
  have he : p.1 * r.2 = r.1 * p.2 := parallel hb₁ ep (hal b hb r hr)
  rw [he,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)

end BeyondBox.AdjacentWeights
