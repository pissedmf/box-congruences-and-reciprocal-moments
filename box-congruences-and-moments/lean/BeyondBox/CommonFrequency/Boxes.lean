module

public import BeyondBox.CommonFrequency.Phase

/-!
# The one-sided translated product estimate and its unconditional origin case
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q T A X : ℕ} {D : ℝ}

/-- A pair of positive offsets, with an optional translation in the
second coordinate. -/
def rectangle (z A X : ℕ) (t : ZMod T) : Finset (ℕ × ℕ) :=
  (segmentN X ×ˢ segmentN A).filter fun p =>
    ((z+p.2 : ℕ) : ZMod T) * p.1 = t

/-- The only translated box input. The unconstrained second translation
of the paper is not needed in this statement. -/
def BoxBound (q : ℕ) (D : ℝ) : Prop :=
  ∀ T : ℕ, T ∣ q → 1 < T → ∀ t : ZMod T, IsUnit t → ∀ z A X : ℕ, A ≤ T → X ≤ T →
    ((rectangle z A X t).card : ℝ) ≤ D * (1 + (A:ℝ)*X/T)

theorem rectangle_prefix (z : ℕ) (t : ZMod T) (S : Finset ℕ) (p : ℕ → ℕ → Prop)
    [∀ j u, Decidable (p j u)] (X : ℕ)
    (h : ∀ j ∈ segmentN X, ∀ u ∈ S, p j u → (j,u) ∈ rectangle z A X t) :
    ∑ j ∈ segmentN X, ∑ u ∈ S, (if p j u then (1:ℝ) else 0) ≤
      (rectangle z A X t).card := by
  have hs : ((segmentN X ×ˢ S).filter fun a => p a.1 a.2) ⊆ rectangle z A X t := by
    intro a ha
    obtain ⟨hs,hp⟩ := mem_filter.mp ha
    obtain ⟨hj,hu⟩ := mem_product.mp hs
    exact h _ hj _ hu hp
  have hc := (Nat.cast_le (α := ℝ)).mpr (card_le_card hs)
  rwa [← sum_boole (s := segmentN X ×ˢ S) (p := fun a : ℕ × ℕ => p a.1 a.2),sum_product] at hc

variable [NeZero T]

omit [NeZero T] in
theorem at_origin (hd : Loss q D) (hA : A ≤ q) (hX : X ≤ q)
    (t : ZMod T) :
    ((rectangle 0 A X t).card : ℝ) ≤ D * (1 + (A:ℝ)*X/T) := by
  let f (p : ℕ × ℕ) := p.2*p.1 / T
  let I := range (A*X/T + 1)
  let S := rectangle 0 A X t
  have props (p) (h : p ∈ S) :
      0 < p.2*p.1 ∧ p.2*p.1 ≤ A*X ∧ (p.2*p.1) % T = t.val := by
    obtain ⟨hs,hp⟩ := mem_filter.mp h
    obtain ⟨hx,ha⟩ := mem_product.mp hs
    obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp hx
    obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
    simp only [zero_add,← Nat.cast_mul] at hp
    exact ⟨Nat.mul_pos ha₁ hx₁,Nat.mul_le_mul ha₂ hx₂,
      by rw [← hp,ZMod.val_natCast]⟩
  have hm : Set.MapsTo f S I := fun p h =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (props p h).2.1))
  have hf (i : ℕ) (_hi : i ∈ I) : ((S.filter fun p => f p = i).card : ℝ) ≤ D := by
    by_cases he : (S.filter fun p => f p = i).Nonempty
    · obtain ⟨p,hp⟩ := he
      obtain ⟨hp,hi⟩ := mem_filter.mp hp
      have ht (r) (h : r ∈ S.filter fun p => f p = i) : r.2*r.1 = p.2*p.1 := by
        obtain ⟨hr,hri⟩ := mem_filter.mp h
        exact quotient_unique ((props r hr).2.2.trans (props p hp).2.2.symm) (hri.trans hi.symm)
      have hle : (S.filter fun p => f p = i).card ≤ (p.2*p.1).divisors.card := by
        refine card_le_card_of_injOn Prod.snd ?_ ?_
        · intro r hr
          rw [← ht r hr]
          apply Nat.mem_divisors.mpr
          exact ⟨dvd_mul_right _ _,(props r (mem_filter.mp hr).1).1.ne'⟩
        intro r hr s hs e
        have hr' := (props r (mem_filter.mp hr).1).1
        have he' := (ht r hr).trans (ht s hs).symm
        rw [← e] at he'
        exact Prod.ext (Nat.mul_left_cancel (Nat.pos_of_mul_pos_right hr') he') e
      have hq := (props p hp).2.1.trans (Nat.mul_le_mul hA hX)
      exact (Nat.cast_le.mpr hle).trans (hd.divs _ (by nlinarith))
    · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
      exact hd.nn
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  refine (sum_le_sum hf).trans ?_
  unfold I
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,mul_comm,add_comm]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (by
    rw [← Nat.cast_mul]; exact Nat.cast_div_le) _) hd.nn

theorem long_side (z : ℕ) (t : ZMod T) (ht : IsUnit t) (hA : T < A) (X : ℕ) :
    ((rectangle z A X t).card : ℝ) ≤ 2 * ((A:ℝ)*X/T) := by
  let f (p : ℕ × ℕ) := (p.1,p.2/T)
  have hc : (rectangle z A X t).card ≤ (segmentN X ×ˢ range (A/T+1)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro p hp
      obtain ⟨hx,ha⟩ := mem_product.mp (mem_filter.mp hp).1
      exact mem_product.mpr ⟨hx,mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp ha).2))⟩
    intro p hp r hr e
    change (p.1,p.2/T) = (r.1,r.2/T) at e
    have h₁ : p.1 = r.1 := (Prod.mk.inj e).1
    have h₂ := (mem_filter.mp hp).2
    have h₃ := (mem_filter.mp hr).2
    rw [← h₁] at h₃
    have hu : IsUnit (p.1 : ZMod T) := isUnit_of_mul_isUnit_right
      (h₂.symm ▸ ht)
    have he := hu.mul_right_cancel (h₂.trans h₃.symm)
    rw [Nat.cast_add,Nat.cast_add,add_right_inj,ZMod.natCast_eq_natCast_iff] at he
    exact Prod.ext h₁ (quotient_unique he (Prod.mk.inj e).2)
  rw [card_product,segment_card,card_range] at hc
  have hp : (0:ℝ) < T := by exact_mod_cast NeZero.pos T
  have h : 1 ≤ (A:ℝ)/T := (one_le_div hp).mpr (by exact_mod_cast hA.le)
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_left (add_le_add Nat.cast_div_le h)
    (Nat.cast_nonneg _)).trans_eq ?_
  ring

theorem rectangle_bound (hd : Loss q D) (hT : T ∣ q) (hT' : 1 < T)
    (hq : T ≤ q) (hA : A ≤ q) (hX : X ≤ T) (z : ℕ) (hz : z=0 ∨ BoxBound q D)
    (t : ZMod T) (ht : IsUnit t) :
    ((rectangle z A X t).card : ℝ) ≤ 2 * D * (1 + (A:ℝ)*X/T) := by
  have hn := hd.nn
  have hm : D * (1 + (A:ℝ)*X/T) ≤ 2 * D * (1 + (A:ℝ)*X/T) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rcases hz with rfl|hb
  · exact (at_origin hd hA (hX.trans hq) t).trans hm
  rcases le_or_gt A T with h|h
  · exact (hb T hT hT' t ht z A X h hX).trans hm
  refine (long_side z t ht h X).trans ?_
  exact mul_le_mul (by linarith only [hd.one]) (le_add_of_nonneg_left zero_le_one)
    (by positivity) (by positivity)

end BeyondBox.CommonFrequency
