module

public import BeyondBox.CrossLarge.Primitive

/-!
# Charging a reduced-vector box, with multiplicities
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.CrossBase BeyondBox.CrossOutput BeyondBox.GranvilleTwists
open scoped Classical

namespace BeyondBox.CrossLarge


variable {A B : ℤ} {P : ℕ} {s : Scale} {D L Y : ℝ} {y : Entry}

def integral (v : Row) : ℤ × ℤ := (v.1,v.2)

theorem integral_inj : Function.Injective integral := by
  intro x y h
  simpa [integral, Prod.ext_iff] using h

theorem primitive (hy : Ready A B P s y) :
    IsCoprime (integral (reduced y)).1 (integral (reduced y)).2 := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  rw [integral]
  simp only [Int.natAbs_natCast]
  exact Nat.coprime_div_gcd_div_gcd (content_pos hy)

theorem reduced_height (hy : Ready A B P s y) (hL : 1 ≤ L) (hg : L ≤ content y) :
    |((integral (reduced y)).1:ℝ)| ≤ C A B * s.H / L ∧
    |((integral (reduced y)).2:ℝ)| ≤ C A B * s.H / L := by
  have h (u v : ℕ) (hu : content y * u = v) (hv : (v:ℝ) ≤ C A B * s.H) :
      (u:ℝ) ≤ C A B * s.H / L := by
    rw [le_div_iff₀ (zero_lt_one.trans_le hL), mul_comm]
    refine (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg u)).trans ?_
    rw [← Nat.cast_mul, hu]
    exact hv
  simp only [integral, Int.cast_natCast, abs_of_nonneg (show 0 ≤ ((reduced y).1 : ℝ) by positivity),
    abs_of_nonneg (show 0 ≤ ((reduced y).2 : ℝ) by positivity)]
  exact ⟨h _ _ (recover y).1 (coord_upper hy).1, h _ _ (recover y).2 (coord_upper hy).2⟩

theorem charged_box (h : Cost A B s.t D) (hL : 1 ≤ L) (hY : 0 < Y)
    (S : Finset Entry) (hr : ∀ y ∈ S, Ready A B P s y)
    (f : ℕ → ℕ) (hf : ∀ y ∈ S, ∃ p, p ∣ (reduced y).2 ∧ content y = f p)
    (hg : ∀ y ∈ S, L ≤ content y)
    (hp : ∀ y ∈ S, Y ≤ (squarePart (quartic A B (reduced y)):ℝ)) :
    (S.card : ℝ) ≤ D^3 * (1 + (C A B * s.H/L)^2 / Y) := by
  have hL' := zero_lt_one.trans_le hL
  have hH := mul_pos (C_pos A B) (H_pos s)
  have hw := h.box (C A B * s.H / L) Y (div_pos hH hL')
    (div_le_self hH.le hL) hY ((S.image reduced).image integral)
  have hu : ((S.image reduced).card:ℝ) ≤ D * (1 + (C A B * s.H/L)^2 / Y) := by
    rw [← card_image_of_injective (S.image reduced) integral_inj]
    apply hw
    intro v hv
    obtain ⟨w,hw',rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw'
    have he := hr y hy
    have hh := reduced_height he hL (hg y hy)
    exact ⟨primitive he,quartic_ne he,hh.1,hh.2,hp y hy⟩
  refine (project reduced S (D^2) (reduced_fibre h S hr f hf)).trans ?_
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg D)).trans_eq ?_
  rw [← mul_assoc, ← pow_succ]

end BeyondBox.CrossLarge
