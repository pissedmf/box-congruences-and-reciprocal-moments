module

public import BeyondBox.Strips.Length

/-!
# Normalizing a rounded rectangular count by the expected scale
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

open BeyondBox.Pairs.Dilation (sample tile)
open scoped Topology

variable {c u F Z Y q : ℝ} {S T E M : Finset ℕ} {w m d : ℕ}
  {L : Finset (ℕ × ℕ)}

variable {η z x y a b' : ℝ}

def amount (r : ℚ) (u c X H A B : ℝ) :=
  ((tile r u (c/H) X (exp A) (exp B)).card:ℝ)/(X/H)

theorem rounded (m : Rows C X J H ε K r) (hx : 0 < X) (hp : 0 < H)
    (hc : 0 < c) (hu : c ≤ C) (hk : 0 ≤ k) (hb : Box C X J ε k (exp A*X) (exp B*X)) (u : ℝ) :
    |amount r u c X H A B - c*exp (A+B)| ≤
      8*exp (k+A)*H + K*J^2*exp (-ε*k) + (exp A+exp B)*c/X := by
  have hd : exp A*X*(exp B*X) ≤ exp (A+B)*X^2 := le_of_eq (by rw [exp_add]; ring)
  have hn := Nat.floor_le (show 0 ≤ exp A*X by positivity)
  have hs (i) (hi : i ∈ segmentN ⌊exp A*X⌋₊) :=
    And.intro (show 0 < i from (mem_Icc.mp hi).1)
      ((Nat.cast_le.mpr (mem_Icc.mp hi).2).trans hn)
  have he := rectangle m hb hk hc hu hd hs (Nat.floor_le (by positivity)) u
  rw [segment_card,← Size.box,← Dilation.tile_eq hx] at he
  have hh := (abs_sub_le _ _ _).trans (add_le_add he
    (Dilation.rounding hx (show 0 < c/H by positivity) A B))
  have hi := mul_le_mul_of_nonneg_left hn (show 0 ≤ 8*exp k by positivity)
  unfold amount
  have h : 0 < X/H := by positivity
  rw [div_sub' h.ne',abs_div,abs_of_pos h,div_le_iff₀ h,exp_add k,
    show X/H*(c*exp (A+B))=c/H*exp (A+B)*X by ring]
  refine hh.trans ?_
  rw [add_mul,add_mul,show (exp A+exp B)*c/X*(X/H)=(exp A+exp B)*(c/H) by field_simp]
  have hf : 8*(exp k*exp A)*H*(X/H)=8*exp k*(exp A*X) := by field_simp
  linarith only [hi,hf]

theorem box_long (h : Sides C X J (exp A*X) (exp B*X)) (hx : 0 < X)
    (hj : 1 ≤ J) (hc : 0 < C) (ε : ℝ) :
    Box (3*C) X J ε (ε*J) (exp A*X) (exp B*X) := by
  have he : exp (J/2) ≤ exp J := exp_le_exp.mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ C*X by positivity)
  refine ⟨by positivity,by positivity,h.area.trans (by gcongr; linarith),Or.inr ?_⟩
  linarith [h.high,h.high',show 0 < C*X*exp J by positivity]

end Thin

end BeyondBox.Pairs
