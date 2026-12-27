module

public import BeyondBox.SparseSieve.Forced
public import BeyondBox.SparseSieve.Scale
public import BeyondBox.SparseSieve.Squarefree

/-!
# A forced family with fixed rectangle, sign and separation
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real Filter BeyondBox.Pairs.PrimeBins

/-- Every eligible point in the square has the same signed obstruction.
The cardinality is a count of distinct denominators as well. -/
structure Obstruction (α L s c₁ x y : ℝ) (j σ : ℤ) (r b : ℚ) : Prop where
  pos : 0 < L
  basis : Basis α L r b
  many : mag L 17.8 / (10000*L) ≤
    ((family r.den b.den (mag L 8.9) (mag L 7.48)).card:ℝ)
  distinct : ((family r.den b.den (mag L 8.9) (mag L 7.48)).image
    (form r.den b.den)).card = (family r.den b.den (mag L 8.9) (mag L 7.48)).card
  all : ∀ v ∈ family r.den b.den (mag L 8.9) (mag L 7.48),
    ForcedAt L s c₁ x y j σ r b v

variable {α L s : ℝ}

theorem buffered_card (hl : LowerSieve) (hu : UpperSieve) (hm : Mertens) :
    ∀ᶠ L : ℝ in atTop, ∀ r b : ℚ, Basis α L r b →
      mag L 17.8 / (10000*L) ≤ ((family r.den b.den (mag L 8.9) (mag L 7.48)).card:ℝ) ∧
      ((family r.den b.den (mag L 8.9) (mag L 7.48)).image (form r.den b.den)).card =
        (family r.den b.den (mag L 8.9) (mag L 7.48)).card := by
  filter_upwards [squarefree_grid hl hu hm,mag_absorb 3 (show (8.9:ℝ)<31 by norm_num),
    eventually_gt_atTop (0:ℝ)] with L h h₁ hL
  intro r b hb
  have hw := hb.q₀ hL.le
  refine ⟨h _ _ hb.coprime hw (hb.grow.trans hb.high) (hw.trans hb.grow) hb.high,
    distinct_family (mag_pos _ _).le hb.coprime ?_ _⟩
  linarith only [h₁,hw,mag_pos L 8.9]

/-- C04, Theorem grid. The subsequence is expressed by frequent occurrence
at infinity in the natural-number filter. The rational target keeps the original cutoff. -/
theorem prescribed_center (hl : LowerSieve) (hu : UpperSieve) (hm : Mertens)
    (hα : ExponentTwo α) (hs : 0 < s) (hf : ¬ PairLaw α s) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ≤ 2 ∧ y ≤ 2 ∧
      ∃ j ∈ multipliers, ∃ σ ∈ signs, ∃ c₁ : ℝ, 0 < c₁ ∧
      ∃ᶠ N : ℕ in atTop, 0 < N ∧ ∃ n : ℕ, First α (base N) n ∧
        Obstruction α (base N) s c₁ x y j σ (α.convergent n) (α.convergent (n+1)) := by
  obtain ⟨x,y,hx,hy,hx',hy',j,hj,σ,hσ,c₁,hgap,hbad⟩ := simultaneous hα hs hf
  refine ⟨x,y,hx,hy,hx',hy',j,hj,σ,hσ,c₁,hgap,?_⟩
  have hc := base_grows.eventually (buffered_card (α:=α) hl hu hm)
  refine (hbad.and_eventually hc).mono ?_
  rintro N ⟨⟨hN,hL,he⟩,hcard⟩
  obtain ⟨n,hn⟩ := first_exists hα.1 (base N)
  obtain ⟨hb,hall⟩ := he n hn
  obtain ⟨hmany,hins⟩ := hcard _ _ hb
  exact ⟨hN,n,hn,hL,hb,hmany,hins,hall⟩

end BeyondBox.SparseSieve
