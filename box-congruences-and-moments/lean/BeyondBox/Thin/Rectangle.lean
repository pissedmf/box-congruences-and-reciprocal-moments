module

public import BeyondBox.Thin.Rows
public import BeyondBox.Dilation.Round

/-!
# Bounding a selected set of rows in a product sample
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

theorem rectangle (m : Rows C X J H ε K r) (h : Box C X J ε k A B)
    (hk : 0 ≤ k) (hc : 0 < c) (hu : c ≤ C) (hd : A*B ≤ D*X^2)
    (hs : ∀ i ∈ S, 0 < i ∧ (i:ℝ) ≤ A) (hn : (n:ℝ) ≤ B) (u : ℝ) :
    |((region (sample r u (c/H) X D) S (segmentN n)).card:ℝ) - S.card*(n*(c/H/X))| ≤
    8*exp k*S.card + K*J^2*(X/H)*exp (-ε*k) := by
  have he (i) (hi : i ∈ S) := And.intro (hs i hi).1 (Dilation.product_cut hd (hs i hi).2 hn)
  exact (Dilation.discrepancy r X D u (c/H) he).trans (m h hk hc hu hn hs u)

structure Setup (C X J H ε K c u : ℝ) (r : ℚ) (M : Finset ℕ) : Prop extends Scale ε X J where
  thinning : 1 ≤ H
  magnitude : H ≤ width ε J
  bigC : 1 ≤ C
  cp : 0 < c
  bound : c ≤ C
  kp : 0 < K
  discrepancy : Rows (3*C) X J H ε K r
  arc : ∀ w ∈ M, inside r u (c/H/X) w

variable (g : Setup C X J H ε K c u r M)
include g

theorem Setup.hp : 0 < H := zero_lt_one.trans_le g.thinning

theorem Setup.cp' : 0 < C := zero_lt_one.trans_le g.bigC

theorem Setup.up : H ≤ exp J := by
  refine g.magnitude.trans (exp_le_exp.mpr ?_)
  nlinarith [g.jp,g.ep]

theorem Setup.bound_rows (h : Box (3*C) X J ε k A B) (hk : 0 ≤ k)
    (hs : S ⊆ segmentN ⌊A⌋₊) (hf : 0 ≤ F) (hF : (S.card:ℝ) ≤ A*F) :
    ((region M S (segmentN ⌊B⌋₊)).card:ℝ) ≤
      9*C^3 * F * (X/H) + 8 * exp k * (A*F) + K*J^2*(X/H)*exp (-ε*k) := by
  have hx := g.xp
  have hh := g.hp
  have hc := g.cp'
  have ha := h.left
  have hb := h.right
  have he (i) (hi : i ∈ S) := And.intro (show 0 < i from (mem_Icc.mp (hs hi)).1)
    ((Nat.cast_le.mpr (mem_Icc.mp (hs hi)).2).trans (Nat.floor_le ha))
  have hn := Nat.floor_le hb
  have ht := rectangle g.discrepancy h hk g.cp (show c ≤ 3*C by linarith [g.bound])
    h.area he hn u
  have hi : region M S (segmentN ⌊B⌋₊) ⊆
      region (sample r u (c/H) X ((3*C)^2)) S (segmentN ⌊B⌋₊) := by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj,hm⟩ := mem_region.mp hij
    have hy := mem_Icc.mp hj
    exact mem_region.mpr ⟨hi,hj,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (he _ hi).1 hy.1,
      Dilation.product_cut h.area (he _ hi).2 ((Nat.cast_le.mpr hy.2).trans hn)⟩,g.arc _ hm⟩⟩
  refine (Nat.cast_le.mpr (card_le_card hi)).trans ?_
  have hp := g.cp
  have hm : S.card * (⌊B⌋₊ * (c/H/X)) ≤ 9*C^3*F*(X/H) := by
    refine le_trans (b:=A*F*(B*(C/H/X))) (by have := g.bound; gcongr) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h.area (by positivity : 0 ≤ C/H/X)) hf) |>.trans_eq ?_
    · exact le_of_eq (by ring)
    field_simp
    ring
  linarith only [hm,(abs_le.mp ht).2,mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 8*exp k)]

end Thin

end BeyondBox.Pairs
