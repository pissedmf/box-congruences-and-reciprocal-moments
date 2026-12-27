module

public import BeyondBox.SquareTail.Cell

/-!
# A tuple outside the exceptional locus with a large product of moduli
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareTail

open Real MvPolynomial

variable {A S F B : Finset Site} {T X Y a b c : ℝ} {p q l K s : ℕ}

theorem Regular.large_levels (h : Regular A T X Y a b c)
    (hT : 0 < T) (hX : X ≤ Y) (hs : (S.card : ℝ) ≤ A.card * T^2)
    (hm : T^27 * X * Y ≤ (S.card : ℝ)) :
    T^25 ≤ a ∧ T^25 ≤ b ∧ T^25 ≤ c := by
  have hx : 0 < X := zero_lt_one.trans_le (h.posA.trans h.capA)
  have hy : 0 < Y := hx.trans_le hX
  have ha : 0 < a := zero_lt_one.trans_le h.posA
  have hb : 0 < b := zero_lt_one.trans_le h.posB
  have hc : 0 < c := zero_lt_one.trans_le h.posC
  have h₁ : T^25 * (X*Y) ≤ a*b*c := by
    refine le_trans ?_ h.above
    apply le_of_mul_le_mul_right _ (show 0 < T^2 by positivity)
    rw [show T^25*(X*Y)*T^2 = T^27*X*Y by ring]
    exact hm.trans hs
  have hu {d : ℝ} (hh : a*b*c ≤ d * (X*Y)) : T^25 ≤ d :=
    le_of_mul_le_mul_right (h₁.trans hh) (mul_pos hx hy)
  refine ⟨hu ?_,hu ?_,hu ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h.capB ha.le) h.capC hc.le (by positivity)
  · rw [mul_comm a b,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h.capA hb.le) h.capC hc.le (by positivity)
  · rw [mul_comm _ c]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h.capA (h.capB.trans hX) hb.le hx.le) hc.le

theorem cell_volume (h : Regular A T X Y a b c) (hf : Selected A F T a b c p q l)
    (hT : 0 < T) (hB : (F.card:ℝ) ≤ (p:ℝ)*q*l*(B.card:ℝ)) :
    T^58 ≤ 32768 * (B.card:ℝ) := by
  have ha : 0 < a := zero_lt_one.trans_le h.posA
  have hb : 0 < b := zero_lt_one.trans_le h.posB
  have hc : 0 < c := zero_lt_one.trans_le h.posC
  have h₁ := hf.volume.2
  have h₂ := h.below.trans (mul_le_mul_of_nonneg_right hf.mass (sq_nonneg T))
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 8)) (sq_nonneg T))
  apply le_of_mul_le_mul_right _ (show 0 < a*b*c*T^2 by positivity)
  calc
    _ = a*b*c*T^60 := by ring
    _ ≤ (8*((p:ℝ)*q*l*B.card)*T^2)*T^60 :=
      mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = ((p:ℝ)*q*l*T^60)*(8*B.card*T^2) := by ring
    _ ≤ (4096*a*b*c)*(8*B.card*T^2) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by ring

theorem enough {n : ℕ} (hT : 100 ≤ T) (hn : (n:ℝ) ≤ T)
    (hv : T^58 ≤ 32768 * (B.card:ℝ)) :
    3 * n * (T^25)^2 < (B.card:ℝ) := by
  have ht : 0 < T := by linarith
  have h₂ : (98304:ℝ) < T^7 := by
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 7)
    norm_num
  have h₃ := mul_lt_mul_of_pos_right h₂ (show 0 < T^51 by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hn (show 0 ≤ T^50 by positivity)
  linarith

/-- This statement is independent of the height comparison. The set S may
be any finite subset with the indicated coordinate and fibre bounds. -/
theorem tuple {N : ℕ} (hT : 100 ≤ T) (ht : 1 ≤ log T) (hP : PrimeThreshold T)
    (hK : (K : ℝ) ≤ T) (hn : (N : ℝ) + 1 ≤ T)
    (hXY : X ≤ Y) (hY : Y ≤ T^N) (hu : log (16*Y) ≤ T)
    (hS : SmallLogs S T) (hs : S.Nonempty) (h : Caps S X X Y)
    (hm : T^27 * X * Y ≤ (S.card : ℝ)) {f : RingAt (3*s)} (hf : f ≠ 0)
    (hd : (f.totalDegree : ℝ) ≤ T) :
    ∃ p q l : ℕ, ∃ y : Fin s → Site, (∀ i, y i ∈ S) ∧
      Auxiliary y K p q l ∧ eval (coordinates s y) f ≠ 0 ∧
      (S.card : ℝ) ≤ (p:ℝ)*q*l*T^62 := by
  have ht' : 0 < T := by linarith
  obtain ⟨A,a,b,c,hAS,hA,hsize,hreg⟩ := regularize hs hn hXY hY h
  obtain ⟨ha,hb,hc⟩ := hreg.large_levels ht' hXY hsize hm
  obtain ⟨p,q,l,F,hsel⟩ := select_primes hT ht hP hXY hu (hS.mono hAS) hreg ha hb hc
  have hpos : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  have hF : F.Nonempty := by
    have hmass := hsel.mass
    exact card_pos.mp (by exact_mod_cast (show 0 < (F.card:ℝ) by linarith))
  obtain ⟨B,hBF,hB,hvol,hdp,huq,hvl⟩ :=
    room hF hsel.first.prime hsel.second.prime hsel.third.prime
  have hbranches := many_branches (hsel.caps hBF hB hdp huq hvl)
    (enough hT hd (cell_volume hreg hsel ht' hvol))
  obtain ⟨y,hy,hfy⟩ := escape hbranches hf le_rfl
  refine ⟨p,q,l,y, fun i => hAS (hsel.subset (hBF (hy i))),
    hsel.auxiliary hBF hy hK hdp huq hvl, hfy, hsize.trans ?_⟩
  rw [show T^62 = T^60*T^2 by ring, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hreg.above.trans hsel.volume.1) (sq_nonneg _)

end BeyondBox.SquareTail
