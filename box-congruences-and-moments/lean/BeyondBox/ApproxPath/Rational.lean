module

public import BeyondBox.ApproxPath.Zero
public import BeyondBox.ApproxPath.Polygon

/-!
# Power-saving rational rectangle and polygon bounds
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs BeyondBox.Pairs.Limit
open scoped Classical

namespace BeyondBox.ApproxPath

open Size BeyondBox.MultiplierMoment

variable {N x y : ℕ} {s σ ρ ν C t a b : ℝ} {u r : ℚ}

theorem both_signs (h : BoxTest u N s σ ρ C) (h' : BoxTest (-u) N s σ ρ C)
    (hN : 0 < N) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hl : s/2 ≤ t) (hu : t ≤ 2*s) (ht : 0 < t) (ht' : 2*(t*(N:ℝ)^(-σ)) < 1)
    (hx : x ≤ 2*N) (hy : y ≤ 2*N) :
    |((initialBox (closeZero u (t*(N:ℝ)^(-σ))) x y).card : ℝ) -
      2*(t*(N:ℝ)^(-σ))*x*y| ≤ (2*C+zeroCost σ ρ)*(N:ℝ)^(2-σ-ρ) := by
  have hp := abs_le.mp (h.2 t hl hu x y hx hy)
  have hm := abs_le.mp (h'.2 t hl hu x y hx hy)
  have hz := zero_saving hσ hρ hN u.den_pos h.1 hx hy
  have hz' := Nat.cast_nonneg (α:=ℝ) (initialBox (u.den ∣ ·) x y).card
  rw [count_signs u x y (by positivity) ht',abs_le]
  simp only [Rat.neg_den,mul_right_comm t ((N:ℝ)^(-σ)) (u.den:ℝ)] at hm ⊢
  constructor <;> linarith only [hp,hm,hz,hz']

theorem floor_area (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) (hu : a ≤ 2) (hv : b ≤ 2) :
    |(⌊a*N⌋₊:ℝ) * ⌊b*N⌋₊ - (N:ℝ)^2*(a*b)| ≤ 4*N := by
  have hp := Nat.floor_le (show 0 ≤ a*N by positivity)
  have hq := Nat.floor_le (show 0 ≤ b*N by positivity)
  have hr := Nat.lt_floor_add_one (a*N)
  have hs := Nat.lt_floor_add_one (b*N)
  have h₁ : b*N ≤ 2*(N:ℝ) := by gcongr
  have h₂ : (⌊a*N⌋₊:ℝ) ≤ 2*(N:ℝ) := hp.trans (by gcongr)
  have h₃ := mul_le_mul hp hq (by positivity) (by positivity)
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hr.le (show 0 ≤ b*N by positivity),
      mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg (α:=ℝ) ⌊a*N⌋₊),h₁,h₂]
  · linarith only [h₃,Nat.cast_nonneg (α:=ℝ) N]

def rectCost (σ ρ C s : ℝ) := 2*C + zeroCost σ ρ + 16*s

theorem corner_count (h : BoxTest u N s σ ρ C) (h' : BoxTest (-u) N s σ ρ C)
    (hN : 0 < N) (hσ : 0 < σ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hl : s/2 ≤ t) (hu : t ≤ 2*s) (ht : 0 < t) (ht' : 2*(t*(N:ℝ)^(-σ)) < 1) :
    Rectangles (closeZero u (t*(N:ℝ)^(-σ))) N (2*t*(N:ℝ)^(2-σ))
      (rectCost σ ρ C s * (N:ℝ)^(2-σ-ρ)) := by
  intro a b ha hb h₁ h₂
  have hnx : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by positivity
  have hf {a : ℝ} (ha : 0 < a) (h₁ : a ≤ 2) : ⌊a*N⌋₊ ≤ 2*N := by
    have he : (⌊a*N⌋₊:ℝ) ≤ 2*N := (Nat.floor_le (by positivity)).trans (by gcongr)
    exact_mod_cast he
  have hb' := both_signs h h' hN hσ hρ hl hu ht ht' (hf ha h₁) (hf hb h₂)
  have hz := mul_le_mul_of_nonneg_left (floor_area hN ha hb h₁ h₂)
    (show 0 ≤ 2*(t*(N:ℝ)^(-σ)) by positivity)
  rw [← abs_of_nonneg (show 0 ≤ 2*(t*(N:ℝ)^(-σ)) by positivity)] at hz
  rw [← abs_mul,abs_of_pos (show 0 < 2*(t*(N:ℝ)^(-σ)) by positivity)] at hz
  have hr : 2*(t*(N:ℝ)^(-σ))*(4*N) ≤ 16*s*(N:ℝ)^(2-σ-ρ) := by
    calc
      _ = 8*t*(N:ℝ)^(-σ+1) := by rw [Real.rpow_add hp,Real.rpow_one]; ring
      _ ≤ _ := mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hnx
        (by linarith)) (by positivity) (by linarith)
  have he : rect (closeZero u (t*(N:ℝ)^(-σ))) N a b =
      initialBox (closeZero u (t*(N:ℝ)^(-σ))) ⌊a*N⌋₊ ⌊b*N⌋₊ := rfl
  have hh : (N:ℝ)^(2-σ) = (N:ℝ)^(-σ)*N^2 := by
    rw [show 2-σ = -σ+2 by ring,Real.rpow_add hp,Real.rpow_two]
  rw [he,abs_le,rectCost,hh]
  constructor <;> linarith only [abs_le.mp hb',abs_le.mp (hz.trans hr)]

theorem rectCost_pos (σ ρ : ℝ) (hC : 0 < C) (hs : 0 < s) : 0 < rectCost σ ρ C s := by
  unfold rectCost
  have hz := zeroCost_pos σ ρ
  positivity

theorem sign_in {j : ℕ} (hj : j ∈ ({1,2,4} : Finset ℕ)) :
    (j:ℤ) ∈ signs ∧ -(j:ℤ) ∈ signs := by
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl | rfl | rfl <;> decide

theorem six_corners (h : ∀ j ∈ signs, BoxTest (j*r) N s σ ρ C)
    (hN : 0 < N) (hσ : 0 < σ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hl : s/2 ≤ t) (hu : t ≤ 2*s) (ht : 0 < t) (ht' : 2*(t*(N:ℝ)^(-σ)) < 1) :
    ∀ j ∈ ({1,2,4} : Finset ℕ),
      Rectangles (fun w => closeZero r (t*(N:ℝ)^(-σ)) (j*w)) N (2*t*(N:ℝ)^(2-σ))
        (rectCost σ ρ C s * (N:ℝ)^(2-σ-ρ)) := by
  intro j hj
  obtain ⟨hp,hm⟩ := sign_in hj
  have hneg := h _ hm
  rw [Int.cast_neg,neg_mul] at hneg
  have hz := corner_count (h _ hp) hneg hN hσ hρ hρ' hl hu ht ht'
  have he : (fun w => closeZero r (t*(N:ℝ)^(-σ)) (j*w)) =
      closeZero (((((j:ℤ):ℚ)*r):ℚ):ℝ) (t*(N:ℝ)^(-σ)) := by
    funext w
    simp [closeZero,mul_assoc,mul_left_comm (r:ℝ) (j:ℝ)]
  rwa [he]

end BeyondBox.ApproxPath
