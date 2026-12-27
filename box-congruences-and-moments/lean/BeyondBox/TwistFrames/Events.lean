module

public import BeyondBox.TwistFrames.Allowance

/-!
# Counting the number of times that a vector enters the discarded rows
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

open BeyondBox.TwistEuler

variable {n : ℕ} {A B : ℤ} {J : Finset (Fin (n+1))} (D : Colors A B J)

namespace Colors

abbrev Event := Entry (P n D.bad) Vec

structure Events (S : Finset D.Event) (X Y M : ℝ) : Prop where
  primitive : ∀ y ∈ S, VPrim y.2.2
  positive : ∀ y ∈ S, 0 < Q A B y.2.2
  bounded : ∀ y ∈ S, ((Q A B y.2.2).natAbs:ℝ) ≤ X^2
  height : ∀ y ∈ S, H y.2.2 ≤ M*Y
  divisibility : ∀ y ∈ S, (m y.1*y.2.1)^2 ∣ (Q A B y.2.2).natAbs
  assigned : ∀ y ∈ S, D.assignment (m y.1) (tag A B (m y.1) y.2.2) = y.1

variable {D} {S : Finset D.Event} {X Y M η : ℝ} (W : D.Events S X Y M)

include W in
theorem Events.mult (Z : Allowance A B η X M) {T : Finset D.Event}
    (ht : T ⊆ S) (v : Vec) :
    ((T.filter fun y => y.2.2 = v).card:ℝ) ≤ M^2 := by
  let F := T.filter fun y => y.2.2 = v
  let N := (Q A B v).natAbs
  by_cases h : F.Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨hx,hv⟩ := mem_filter.mp hx
    have hp : 0 < N := by
      have hq := W.positive x (ht hx)
      rw [hv] at hq
      exact Int.natAbs_pos.mpr hq.ne'
    have hn : (N:ℝ) ≤ X^2 := by
      have hh := W.bounded x (ht hx)
      rwa [hv] at hh
    have he : F.card ≤ (N.divisors ×ˢ N.divisors).card := by
      refine card_le_card_of_injOn (fun y : D.Event => (m y.1,y.2.1)) ?_ ?_
      · intro y hy
        obtain ⟨hy,hv'⟩ := mem_filter.mp hy
        have hd := W.divisibility y (ht hy)
        rw [hv'] at hd
        have hd' := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hd
        exact mem_product.mpr ⟨Nat.mem_divisors.mpr
          ⟨dvd_trans (dvd_mul_right ..) hd',hp.ne'⟩, Nat.mem_divisors.mpr
          ⟨dvd_trans (dvd_mul_left ..) hd',hp.ne'⟩⟩
      · rintro ⟨p,k,y⟩ hy ⟨q,l,z⟩ hz h
        obtain ⟨hy,hy'⟩ := mem_filter.mp hy
        obtain ⟨hz,hz'⟩ := mem_filter.mp hz
        have hp := W.assigned _ (ht hy)
        have hq := W.assigned _ (ht hz)
        have he : m p = m q := congrArg Prod.fst h
        have hk : k = l := congrArg Prod.snd h
        change y = v at hy'
        change z = v at hz'
        dsimp only at hp hq
        rw [he,hy'] at hp
        rw [hz'] at hq
        have he' := hp.symm.trans hq
        rw [he',hk,hy',hz']
    rw [card_product] at he
    have ht' : (F.card:ℝ) ≤ (N.divisors.card:ℝ)^2 := by
      rw [pow_two]
      exact_mod_cast he
    exact ht'.trans (pow_le_pow_left₀ (by positivity) (Z.divisors N hp hn) _)
  · change (F.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp h]
    simp [sq_nonneg]

private theorem absorb_crowd (Z : Allowance A B η X M)
    {L : ℝ} (hL : L ≤ M) (hL0 : 0 ≤ L) (q : ℕ) :
    8*L*(1+(M*Y)^2/(q:ℝ)^2)*M^2 ≤ X^(lossExp η)*(1+Y^2*(1/(q:ℝ)^2)) := by
  have hm := Z.pos
  have h1 : 1 ≤ M^2 := one_le_pow₀ Z.one
  have h2 : 1+(M*Y)^2/(q:ℝ)^2 ≤ M^2 * (1+Y^2*(1/(q:ℝ)^2)) := by
    simp only [div_eq_mul_inv]
    linarith
  have h3 := mul_le_mul Z.eight hL hL0 hm.le
  have h4 := mul_le_mul h3 h2 (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right h4 (sq_nonneg M)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right Z.cost (by positivity : 0 ≤ 1+Y^2*(1/(q:ℝ)^2)))
  exact le_of_eq (by ring)

include W in
theorem Events.crowd (Z : Allowance A B η X M) (hY : 0 < Y)
    {q : ℕ} (hq : 0 < q) {T : Finset D.Event} (ht : T ⊆ S)
    (hs : ∀ y ∈ T, q^2 ∣ (Q A B y.2.2).natAbs) :
    (T.card:ℝ) ≤ X^(lossExp η)*(1+Y^2*(1/(q:ℝ)^2)) := by
  have hm := Z.pos
  have hx := zero_lt_one.trans Z.x
  by_cases h : T.Nonempty
  · obtain ⟨y,hy⟩ := h
    have hi : 0 < (Q A B y.2.2).natAbs :=
      Int.natAbs_pos.mpr (W.positive _ (ht hy)).ne'
    have hle : (q:ℝ) ≤ X^2 := by
      have hd := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (hs _ hy)
      exact (Nat.cast_le.mpr (Nat.le_of_dvd hi hd)).trans (W.bounded _ (ht hy))
    have hu : (T.card:ℝ) ≤ ((T.image fun y => y.2.2).card:ℝ) * M^2 := by
      convert count_via_image (M := M^2) T (fun y => y.2.2) (fun v => by
        convert W.mult Z ht v using 2
        apply congrArg Finset.card
        ext x
        simp) using 2
      apply congrArg Nat.cast
      apply congrArg Finset.card
      ext x
      simp
    refine hu.trans ((mul_le_mul_of_nonneg_right
      (global_crowd A B q hq (M*Y) (by positivity) _ ?_) (sq_nonneg M)).trans
      (absorb_crowd Z (Z.roots q hq hle) (Nat.cast_nonneg _) q))
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact ⟨W.primitive _ (ht hx),W.height _ (ht hx),hs x hx⟩
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    positivity

end Colors

end BeyondBox.TwistFrames
