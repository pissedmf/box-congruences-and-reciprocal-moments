module

public import BeyondBox.DoublePell.NormBounds
public import BeyondBox.DoublePell.General

/-!
# Inverse-rank gaps at every scale in the norm-two case
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

variable {d : ℕ} {α : ℝ}

/-- A geometric family of pairs covers every sufficiently large rank. -/
theorem orbit_gap {H P E : ℝ} (hH : 0 < H) (hP : 1 < P) (hE : 0 ≤ E)
    (hg : ∀ n N : ℕ, H * (P^n)^2 ≤ N → δ α N * (P^n)^2 ≤ E) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N → δ α N ≤ B / N := by
  have hp := zero_lt_one.trans hP
  have hp' : 1 < P^2 := by nlinarith
  obtain ⟨N₀,h₀⟩ := exists_nat_gt H
  let C := (E+1) * (H*P^2)
  have hC : 0 < C := by unfold C; positivity
  have h : ∀ N : ℕ, N₀ ≤ N → δ α N ≤ C * 1 / N := by
    intro N hN
    have hN' := h₀.trans_le (show (N₀ : ℝ) ≤ N by exact_mod_cast hN)
    have hn := hH.trans hN'
    obtain ⟨n,hl,hu⟩ := exists_nat_pow_near ((one_le_div hH).mpr hN'.le) hp'
    have he : (P^2)^n = (P^n)^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    rw [le_div_iff₀ hH,he,mul_comm] at hl
    rw [div_lt_iff₀ hH,pow_succ,he] at hu
    rw [mul_one,le_div_iff₀ hn]
    calc
      _ ≤ δ α N * ((P ^ n)^2 * P^2 * H) :=
        mul_le_mul_of_nonneg_left hu.le (δ_nonneg _ _)
      _ = δ α N * (P^n)^2 * (H*P^2) := by ring
      _ ≤ C := mul_le_mul_of_nonneg_right ((hg n N hl).trans (by linarith)) (by positivity)
  obtain ⟨B,hB,h'⟩ := extend_gap (F := fun _ => 1) hC (fun _ _ => le_rfl) h
  exact ⟨B,hB,fun N hN => by simpa only [mul_one] using h' N hN⟩

theorem NormPair.upper (p : NormPair d α) (hd : 0 < d) (hs : ¬ IsSquare d)
    (hα : 0 < α) (hi : Irrational α) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N → δ α N ≤ B / N := by
  obtain ⟨z,_,_,hz,hn,_⟩ := pell_exists hd hs
  obtain ⟨K,hK,hg⟩ := paired_gap hα hi
  have hM := p.bound.1
  have hM' := zero_lt_one.trans_le hM
  let E := 8 * |(p.num p.w : ℝ) - α * p.den p.e|
  apply orbit_gap (H := (K : ℝ)*p.M^2) (by positivity) hz (show 0 ≤ E by unfold E; positivity)
  intro n N hN
  have hn' : posEmb (z^n) * negEmb (z^n) = 1 := by
    rw [map_pow,map_pow,← mul_pow,hn,one_pow]
  have hz' : 1 ≤ posEmb (z^n) := by rw [map_pow]; exact one_le_pow₀ hz.le
  have hr : K * (p.M * posEmb (z^n))^2 ≤ N := by
    rw [map_pow,mul_pow,← mul_assoc]
    exact hN
  have h := hg (one_le_mul_of_one_le_of_one_le hM hz') hr (p.split_num hd hn' hz')
    (p.split_den hd hn' hz') (p.num_ne_zero hn')
  apply (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq
  rw [mul_assoc,← map_pow,p.error_scaled hd hn']

/-- A rational multiple of the radical times a field square, in a field representing two. -/
theorem billiard_norm_two (hd : 0 < d) (hs : ¬ IsSquare d) (hα : 0 < α)
    (hi : Irrational α) (hf : InField d α) (hw : NormTwo d)
    {r : ℚ} {b : ℝ} (hr : 0 < r) (hb : InField d b) (hb0 : b ≠ 0)
    (he : α = (r : ℝ)*Real.sqrt d*b^2) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ N : ℕ, 2 ≤ N →
      c / N ≤ δ α N ∧ δ α N ≤ B / N := by
  obtain ⟨p⟩ := norm_pair_exists hs hw hr hb hb0 he
  obtain ⟨B,hB,h⟩ := p.upper hd hs hα hi
  obtain ⟨c,hc,h'⟩ := billiard_lower hs hα hi hf
  exact ⟨c,B,hc,hB,fun N hN => ⟨h' N hN,h N hN⟩⟩

end BeyondBox.DoublePell
