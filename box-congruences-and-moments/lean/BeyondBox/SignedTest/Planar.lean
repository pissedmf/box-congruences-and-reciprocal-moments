module

public import BeyondBox.SignedTest.Growth
public import BeyondBox.SignedTest.Dyadic

/-!
# Counting in half-open planar rectangles by finite quotient growth
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


open Plane

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- In an arbitrary integer lattice given by a finite quotient, reciprocal
shortest length controls translated rectangle discrepancy. The metric is the
maximum of the two coordinates after rescaling by the side lengths. -/
theorem planar (φ : (ℤ × ℤ) →+ G) (hs : Function.Surjective φ)
    (a b : ℝ) {U V t : ℝ} (hU : 0 < U) (hV : 0 < V) (ht : 0 < t)
    (hker : ∀ p : ℤ × ℤ, φ p = 0 → |(p.1:ℝ)| < t * U → |(p.2:ℝ)| < t * V → p = 0) :
    |(((rect a b U V).filter (fun p => φ p = 0)).card : ℝ) - U*V / Fintype.card G| ≤
      1000 * (1 + 1/t) := by
  let u := min t 1
  have hu : 0 < u := lt_min ht zero_lt_one
  have hu' : u ≤ 1 := min_le_right _ _
  have hut : u ≤ t := min_le_left _ _
  have hi := tiny_injective (φ := φ) hU hV hu fun p hp h₁ h₂ =>
    hker p hp (h₁.trans_le (mul_le_mul_of_nonneg_right hut hU.le))
      (h₂.trans_le (mul_le_mul_of_nonneg_right hut hV.le))
  let H : ℝ := Fintype.card G
  let C : ℝ := ((rect a b U V).filter (fun p => φ p = 0)).card
  have hH : 0 < H := by unfold H; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hi' : max 1 (u/3*U) * max 1 (u/3*V) ≤ H := by
    apply (volume hU.le hV.le (show 0 ≤ u/3 by positivity)).trans
    rw [← card_image_of_injOn hi]
    exact Nat.cast_le.mpr (card_le_univ _)
  obtain ⟨_,h₁,h₂,h₃⟩ := small_side hU hV hu hi'
  let s := min 1 (24*H/(u*U*V))
  let B : ℝ := ((box U V s).image φ).card
  have hs₀ : u/3 ≤ s := le_min (by linarith) ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have hs₁ : 0 ≤ s := by linarith
  have hs₂ : s ≤ 1 := min_le_left _ _
  have hs₃ : s*u*U*V ≤ 24*H := by
    rw [mul_assoc _ U V,mul_assoc s u,← mul_assoc u U V]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hB : B ≤ H := Nat.cast_le.mpr (card_le_univ _)
  have hb : max 1 (u/3*U) * max 1 (u/3*V) ≤ B := by
    apply (volume hU.le hV.le (show 0 ≤ u/3 by positivity)).trans
    rw [← card_image_of_injOn hi]
    exact Nat.cast_le.mpr (card_le_card (image_mono φ (box_mono hU.le hV.le hs₀)))
  obtain ⟨hb₀,hb₁,hb₂,_⟩ := small_side hU hV hu hb
  have heq (hs' : s < 1) : s*u*U*V = 24*H := by
    have hs'' : 24*H/(u*U*V) < 1 := (min_lt_iff.mp hs').resolve_left (lt_irrefl _)
    unfold s
    rw [min_eq_right hs''.le]
    field_simp
  have hfull (hs' : s < 1) : (box U V s).image φ = univ := by
    by_contra hn
    have hh : s*u*U*V ≤ 12*B := image_large hs hU hV hu hi hs₀ hn
    linarith [heq hs']
  have hbig : B*C ≤ (U+2*s*U+1)*(V+2*s*V+1) := by
    have hupp := area_upper (a-s*U) (b-s*V) (show 0 ≤ U+2*s*U by positivity)
      (show 0 ≤ V+2*s*V by positivity)
    apply le_trans _ hupp
    unfold B C
    exact_mod_cast upper_translate (t := s) φ a b (U := U) (V := V)
  have hbound := expand (C := C) hU hV hu hu' hs₁ hs₂ hb₀ hb₁ hb₂
  have hup : u*(C-U*V/H) ≤ 250 := by
    by_cases hf : (box U V s).image φ = univ
    · have hh : B = H := by simp [B,H,hf]
      rw [hh] at hbound hbig
      apply le_of_mul_le_mul_right _ hH
      rw [mul_assoc,sub_mul,div_mul_cancel₀ _ hH.ne']
      linarith [hbound hs₃ hbig]
    have hh : s*u*U*V ≤ 12*B := image_large hs hU hV hu hi hs₀ hf
    have he : s = 1 := le_antisymm hs₂ (le_of_not_gt fun h => hf (hfull h))
    have hg := hbound (by linarith) hbig
    rw [he,one_mul] at hh
    have hc : u*C ≤ 250 := by
      apply le_of_mul_le_mul_right _ (show 0 < B by linarith)
      linarith
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hu.le).trans hc
  have hlow : u*(U*V/H-C) ≤ 250 := by
    by_cases h : s < 1/3
    · have hss := show s < 1 by linarith
      have hx : 1 ≤ s*U := by
        apply le_of_mul_le_mul_right _ (show 0 < u*V by positivity)
        linarith [heq hss]
      have hy : 1 ≤ s*V := by
        apply le_of_mul_le_mul_right _ (show 0 < u*U by positivity)
        linarith [heq hss]
      have hu₁ := mul_pos (show 0 < 1-3*s by linarith) hU
      have hv₁ := mul_pos (show 0 < 1-3*s by linarith) hV
      have hc := area_lower (a+s*U) (b+s*V) (show 0 ≤ U-2*s*U by linarith)
        (show 0 ≤ V-2*s*V by linarith) (show (1-3*s)*U ≤ U-2*s*U-1 by linarith)
        hv₁.le (by linarith)
      have hl : (1-3*s)*U*((1-3*s)*V) ≤ H*C := by
        apply hc.trans
        unfold H C
        exact_mod_cast lower_translate φ a b (hfull hss)
      exact (contract hU hV hu hH hs₁ hs₃ hl).trans (by norm_num)
    have hp := mul_le_mul_of_nonneg_right (le_of_not_gt h) (show 0 ≤ u*U*V by positivity)
    apply le_of_mul_le_mul_right _ hH
    rw [mul_assoc,sub_mul,div_mul_cancel₀ _ hH.ne']
    linarith [show 0 ≤ u*C*H by positivity]
  have hc : |C-U*V/H| ≤ 250/u := by
    rw [abs_sub_le_iff]
    exact ⟨(le_div_iff₀ hu).mpr (by linarith), (le_div_iff₀ hu).mpr (by linarith)⟩
  refine hc.trans ?_
  rcases min_choice t 1 with h|h
  · change u = t at h
    rw [h,show 250/t = 250*(1/t) by ring]
    linarith [one_div_pos.mpr ht]
  · change u = 1 at h
    rw [h]
    linarith [one_div_pos.mpr ht]

end BeyondBox.SignedTest
