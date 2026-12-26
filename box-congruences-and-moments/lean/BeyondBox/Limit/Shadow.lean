module

public import BeyondBox.Limit.Arcs

/-!
# Rational approximation at the scale of a moving arc
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins BeyondBox.Pairs.Dilation
open scoped Topology

namespace Limit

variable {α u l A B C X δ t c ε η : ℝ} {r : ℚ} {P Q : ℕ → Prop} {w i j : ℕ}

variable {R : ℝ → ℝ → Prop}

def Near (R : ℝ → ℝ → Prop) (δ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ α, R X α →
    ∃ r, Window X δ r ∧ |α-(r:ℝ)| * X^3 ≤ ε

def Law (R : ℝ → ℝ → Prop) :=
  ∀ ⦃A B c ε : ℝ⦄, 0 < A → 0 < B → 0 < c → 0 < ε →
    ∀ᶠ X : ℝ in atTop, ∀ α, R X α → ∀ u P, ArcTest α u (c/X) P →
      |((rect P X A B).card:ℝ)/X - c*(A*B)| < ε

theorem shadow (hp : ArcTest α u (c/X) P) (hx : 0 < X) (ha : 0 < A) (hb : 0 < B)
    (he : 0 < η) (h : |α-(r:ℝ)| * X^3 ≤ η/(2*A*B)) :
    tile r (u+η/X) (c-2*η) X A B ⊆ rect P X A B ∧
      rect P X A B ⊆ tile r (u-η/X) (c+2*η) X A B := by
  have hh (i j : ℕ) (hi : i ≤ ⌊A*X⌋₊) (hj : j ≤ ⌊B*X⌋₊) :
      |α-(r:ℝ)| * ((i*j:ℕ):ℝ) ≤ η/(2*X) := by
    have hl := (Nat.cast_le.mpr hi).trans (Nat.floor_le (show 0 ≤ A*X by positivity))
    have hu := (Nat.cast_le.mpr hj).trans (Nat.floor_le (show 0 ≤ B*X by positivity))
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hl hu (Nat.cast_nonneg _) (by positivity))
      (abs_nonneg _)).trans ?_
    rw [le_div_iff₀ (by positivity : 0 < 2*X)]
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*A*B)).mp h]
  constructor
  · rintro ⟨i,j⟩ hj
    obtain ⟨hi,hj,hp'⟩ := mem_tile.mp hj
    exact mem_rect.mpr ⟨hi,hj,(close hp hx he (hh i j hi.2 hj.2)).1 hp'⟩
  rintro ⟨i,j⟩ hj
  obtain ⟨hi,hj,hp'⟩ := mem_rect.mp hj
  exact mem_tile.mpr ⟨hi,hj,(close hp hx he (hh i j hi.2 hj.2)).2 hp'⟩

theorem law (m : Mertens) (a : Tail.Mean) (hδ : 0 < δ) (hl : δ ≤ 1/2)
    (h : Near R δ) : Law R := by
  intro A B c ε ha hb hc he
  let η := min (c/4) (ε/(8*A*B))
  have hi : 0 < η := by unfold η; positivity
  have hj : η ≤ c/4 := min_le_left _ _
  have hk : η*(8*A*B) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [Dilation.rational m a hδ hl (by linarith : 0 < c-2*η) ha hb (half_pos he),
    Dilation.rational m a hδ hl (by positivity : 0 < c+2*η) ha hb (half_pos he),
    h (η/(2*A*B)) (by positivity),eventually_gt_atTop (0:ℝ)] with X hl hu hh hx
  intro α hα u P hp
  obtain ⟨r,hw,hr⟩ := hh α hα
  obtain ⟨hs,ht⟩ := shadow hp hx ha hb hi hr
  have hs' := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)) hx.le
  have ht' := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card ht)) hx.le
  rw [abs_lt]
  constructor
  · linarith only [he,hk,hs',(abs_lt.mp (hl r hw (u+η/X))).1]
  linarith only [he,hk,ht',(abs_lt.mp (hu r hw (u-η/X))).2]

def fractions (δ X α : ℝ) := ∃ r, Window X δ r ∧ (r:ℝ) = α

theorem rational (m : Mertens) (a : Tail.Mean) (hδ : 0 < δ) (hl : δ ≤ 1/2) :
    Law (fractions δ) := by
  apply law m a hδ hl
  intro ε he
  exact Eventually.of_forall fun X α ⟨r,hw,hr⟩ => ⟨r,hw,by rw [hr,sub_self,abs_zero,zero_mul]; exact he.le⟩

end Limit

end BeyondBox.Pairs
