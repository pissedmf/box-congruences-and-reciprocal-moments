module

public import BeyondBox.Targets.Lifts

/-!
# Partition of the long target interval into equal arcs
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Thin
open scoped Topology

namespace Targets

variable {a z : ℤ} {q h i j k d m n u v : ℕ} {x y A B C X ε ρ η θ δ H : ℝ} {r : ℚ}

open BeyondBox.Pairs.Dilation

theorem partition (hn : 0 < (n:ℝ)) (hH : 1 ≤ H)
    (he : (d:ℝ)*(1/H/n) = (k:ℝ)/r.den) (m : ℕ) (z : ℤ) :
    block r.num z r.den m n k =
      ∑ j ∈ range d, ((tile r (startAt r z+j*(1/H/n)) (1/H) n (m/n) 1).card:ℝ) := by
  have hl : (1:ℝ)/H/n ≤ 1 := by
    rw [div_le_iff₀ hn,one_mul,div_le_iff₀ (by linarith : 0 < H)]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ n by exact_mod_cast hn)) hH
  have hH' : 0 < H := by linarith
  have ht : ⌊(m:ℝ)/n*n⌋₊ = m := by rw [div_mul_cancel₀ _ hn.ne',Nat.floor_natCast]
  simp only [block,tile,ht,one_mul,Nat.floor_natCast,← sum_boole,sum_product]
  rw [sum_comm (s := range d)]
  apply sum_congr rfl
  intro u _
  rw [sum_comm (s := range d)]
  apply sum_congr rfl
  intro v _
  rw [pieces (by positivity) hl,he,lifts,← sum_boole]
  simp only [Nat.cast_mul,mul_assoc]

theorem length_choice (hx : 0 < X) (hp : 0 < (q:ℝ)) (hk : 0 < (k:ℝ))
    (hb : 2 ≤ B) (h : (q:ℝ) ≤ k*X*B) :
    ∃ d : ℕ, ∃ H : ℝ, 0 < d ∧ 1 ≤ H ∧ H ≤ B ∧ (d:ℝ)*(1/H/X) = (k:ℝ)/q := by
  let d := ⌊(k:ℝ)*X*B/q⌋₊
  have h₁ : 1 ≤ d := Nat.le_floor (by simpa using (one_le_div hp).mpr h)
  have hd : (1:ℝ) ≤ d := by exact_mod_cast h₁
  have hB : 0 < B := by linarith
  have h₂ : (d:ℝ) ≤ k*X*B/q := Nat.floor_le (by positivity)
  have h₃ : (k:ℝ)*X*B/q < (d:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hp] at h₂
  rw [div_lt_iff₀ hp] at h₃
  refine ⟨d,(d:ℝ)*q/(k*X),h₁,?_,?_,?_⟩
  · rw [one_le_div (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (k:ℝ)*X),
      mul_le_mul_of_nonneg_right hd hp.le]
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · have : 0 < (d:ℝ) := by linarith
    field_simp

end Targets

end BeyondBox.Pairs
