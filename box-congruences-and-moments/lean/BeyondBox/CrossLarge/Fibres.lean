module

public import BeyondBox.CrossLarge.Labels
public import BeyondBox.CrossLarge.Cost

/-!
# Recovering a triple and row over a reduced vector
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.CrossBase BeyondBox.CrossOutput
open scoped Classical

namespace BeyondBox.CrossLarge


variable {A B : ℤ} {P : ℕ} {s : Scale} {D : ℝ} {y z : Entry}

theorem den_pos (hy : Ready A B P s y) : 0 < (addr y).2 :=
  b_pos hy.1 hy.2.toInBox

theorem content_pos (hy : Ready A B P s y) : 0 < content y :=
  Nat.gcd_pos_of_pos_right _ (den_pos hy)

theorem reduced_pos (hy : Ready A B P s y) : 0 < (reduced y).2 := by
  refine Nat.pos_of_ne_zero fun h => (den_pos hy).ne' ?_
  rw [← (recover y).2, h, mul_zero]

theorem reduced_divisors (h : Cost A B s.t D) (hy : Ready A B P s y) :
    ((reduced y).2.divisors.card : ℝ) ≤ D := by
  apply h.div _ (reduced_pos hy)
  have he : (reduced y).2 ≤ (addr y).2 := Nat.div_le_self _ _
  refine ((Nat.cast_le.mpr he).trans (coord_upper hy).2).trans ?_
  have hu : 1 ≤ C A B * s.H := one_le_mul_of_one_le_of_one_le (C_one A B)
    (one_le_pow₀ s.start)
  simpa [Scale.H] using pow_le_pow_right₀ hu (by decide : 1 ≤ 3)

theorem G_eq (A B : ℤ) (ha : addr y = addr z) : G A B y.1 y.2 = G A B z.1 z.2 :=
  congrArg (fun v : Row => TwistAsymptotic.binary A B v.1 v.2) ha

theorem fibre (h : Cost A B s.t D) (S : Finset Entry) (hr : ∀ y ∈ S, Ready A B P s y)
    (ha : ∀ y ∈ S, ∀ z ∈ S, addr y = addr z) : (S.card : ℝ) ≤ D := by
  rcases S.eq_empty_or_nonempty with hs | ⟨w,hw⟩
  · rw [hs, card_empty, Nat.cast_zero]
    exact zero_le_one.trans h.one
  have hv := hr w hw
  have hg := G_pos hv.1 hv.2.toInBox
  have hn := Int.natAbs_pos.mpr hg.ne'
  have hu : ((G A B w.1 w.2).natAbs : ℝ) ≤ (C A B * s.t^1000)^3 := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (show (0:ℝ) < G A B w.1 w.2 by
      exact_mod_cast hg)]
    exact G_le hv
  refine le_trans (Nat.cast_le.mpr ?_) (h.div _ hn hu)
  refine card_le_card_of_injOn (fun y => y.1.q) ?_ ?_
  · intro y hy
    have hy' := hr y hy
    refine Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩
    have hd : (y.1.q:ℤ) ∣ G A B w.1 w.2 := by
      rw [← G_eq A B (ha y hy w hw)]
      exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (G_dvd hy'.1 hy'.2.toTest)
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  · intro y hy z hz hq
    exact label_injective (hr y hy) (hr z hz) (den_pos (hr y hy)) (ha y hy z hz) hq

theorem cover_bound {ι Ω : Type*} [DecidableEq ι]
    (S : Finset ι) (U : Finset Ω) (T : Ω → Finset ι)
    (hc : ∀ y ∈ S, ∃ p ∈ U, y ∈ T p) :
    (S.card : ℝ) ≤ ∑ p ∈ U, ((T p).card : ℝ) := by
  have h : S ⊆ U.biUnion T := fun y hy => mem_biUnion.mpr (hc y hy)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((card_le_card h).trans card_biUnion_le)

/-- For fixed reduced coordinates the content may depend on one divisor of the
reduced denominator. Once this divisor is fixed the original pair is fixed. -/
theorem reduced_fibre (h : Cost A B s.t D) (S : Finset Entry)
    (hr : ∀ y ∈ S, Ready A B P s y)
    (f : ℕ → ℕ) (hf : ∀ y ∈ S, ∃ p, p ∣ (reduced y).2 ∧ content y = f p)
    (w : Row) (hw : w ∈ S.image reduced) :
    ((S.filter fun y => reduced y = w).card : ℝ) ≤ D^2 := by
  let U := S.filter fun y => reduced y = w
  let T := fun p => U.filter fun y => content y = f p
  have hc : ∀ y ∈ U, ∃ p ∈ w.2.divisors, y ∈ T p := by
    intro y hy
    obtain ⟨hy', he⟩ := mem_filter.mp hy
    obtain ⟨p,hp,hf'⟩ := hf y hy'
    exact ⟨p,Nat.mem_divisors.mpr (he ▸ And.intro hp (reduced_pos (hr y hy')).ne'),
      mem_filter.mpr ⟨hy,hf'⟩⟩
  refine (cover_bound U w.2.divisors T hc).trans ?_
  have ht (p : ℕ) (_ : p ∈ w.2.divisors) : ((T p).card : ℝ) ≤ D := by
    refine fibre h (T p) (P := P) (fun y hy => hr y (mem_filter.mp (mem_filter.mp hy).1).1) ?_
    intro y hy z hz
    obtain ⟨hy',hgy⟩ := mem_filter.mp hy
    obtain ⟨hz',hgz⟩ := mem_filter.mp hz
    exact address_eq ((mem_filter.mp hy').2.trans (mem_filter.mp hz').2.symm)
      (hgy.trans hgz.symm)
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,nsmul_eq_mul,sq]
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
  exact mul_le_mul_of_nonneg_right (reduced_divisors h (hr y hy)) (zero_le_one.trans h.one)

end BeyondBox.CrossLarge
