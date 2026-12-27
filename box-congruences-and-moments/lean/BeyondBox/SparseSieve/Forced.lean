module

public import BeyondBox.SparseSieve.Persistence

/-!
# The common signed obstruction across all eligible points
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real Filter MultiplierMoment

variable {α L s δ x y : ℝ} {j σ : ℤ} {r b : ℚ} {v : Point}

/-- The common signed obstruction at the unmodified target. -/
def ForcedAt (L s c₁ x y : ℝ) (j σ : ℤ) (r b : ℚ) (v : Point) : Prop :=
  let Q := form r.den b.den v
  let A := numer r.num b.num v
  mag L 39.9 ≤ Q ∧ (Q:ℝ) ≤ mag L 39.91 ∧ IsCoprime (j*A) (Q:ℤ) ∧
    c₁ ≤ (σ:ℝ) * P Q (j*A) (width L x) (width L y) (cutoff L s Q)

theorem eventual_forcing (hs : 0 < s) (hδ : 0 < δ) (hx : 0 < x) (hy : 0 < y)
    (hx' : x ≤ 2) (hy' : y ≤ 2) (hj : j ∈ multipliers) (hσ : σ ∈ signs) :
    ∀ᶠ L : ℝ in atTop, ∀ r b : ℚ, Basis α L r b →
      ∀ v ∈ family r.den b.den (mag L 8.9) (mag L 7.48),
      δ*mag L 18 < (σ:ℝ) * (boxCount (j * α) (threshold L s) (mag L 20) x y -
        s*mag L 18*(x*y)) → ForcedAt L s (gap s δ) x y j σ r b v := by
  let ε := min 1 (δ/4)
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  have hp := gap_pos hs hδ
  filter_upwards [eventual_shape (α:=α) hx hy hx' hy',eventual_main hs hε,edge_small hε,
    reserve_subpower (by norm_num : (0:ℝ)<0.02),reserve_cost,
    (mag_grows (by norm_num : (0:ℝ)<7.48)).eventually (eventually_gt_atTop 2),
    (mag_grows (by norm_num : (0:ℝ)<2)).eventually (eventually_ge_atTop (392/gap s δ)),
    (mag_grows (by norm_num : (0:ℝ)<22)).eventually (eventually_gt_atTop s)]
    with L hshape hmain hedge hsub hcost hrough hsave hcut
  intro r b hb v hv hbad
  have h := hshape r b hb v hv
  obtain ⟨_,hp',_⟩ := mem_filter.mp hv
  have ha := (unit_multiplier hj (zero_lt_one.trans h.qgt) h.rf hrough).mul_left
    (numer_coprime (link_det hb.link) hp')
  refine ⟨h.qlo,h.qhi,ha,?_⟩
  have he := hcost _ (Nat.floor_le (mag_pos L 60).le)
  have hh : 392/mag L 2 ≤ gap s δ :=
    (div_le_iff₀ (mag_pos _ _)).mpr ((div_le_iff₀' hp).mp hsave)
  have hd := boundary_transfer hb h hj ha he hs ((div_lt_one (mag_pos L 22)).mpr hcut)
  obtain ⟨hw,hmt⟩ := hmain h
  exact transfer (ε:=ε) hσ hs hδ (min_le_left _ _) (by linarith [show ε ≤ δ/4 from min_le_right _ _])
    hh ha (lift_cost he hsub) hw hmt hx hx' hy' hbad (hd.trans (hedge h))

/-- The pointwise failure implication uses no sieve inputs. Abundance of
the family is a separate conclusion in `prescribed_center`. -/
theorem simultaneous (hα : ExponentTwo α) (hs : 0 < s) (hf : ¬ PairLaw α s) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ≤ 2 ∧ y ≤ 2 ∧
      ∃ j ∈ multipliers, ∃ σ ∈ signs, ∃ c₁ : ℝ, 0 < c₁ ∧
      ∃ᶠ N : ℕ in atTop, 0 < N ∧ 0 < base N ∧
        ∀ n : ℕ, First α (base N) n →
          let r := α.convergent n
          let b := α.convergent (n+1)
          Basis α (base N) r b ∧
          ∀ v ∈ family r.den b.den (mag (base N) 8.9) (mag (base N) 7.48),
            ForcedAt (base N) s c₁ x y j σ r b v := by
  obtain ⟨δ,hδ,j,hj,x,y,σ,hσ,hbad⟩ := signed_failure hα.1 hs hf
  obtain ⟨_,hx,hy,hx',hy',_⟩ := hbad.exists
  refine ⟨x,y,hx,hy,hx',hy',j,hj,σ,hσ,gap s δ,gap_pos hs hδ,?_⟩
  have h₁ := base_grows.eventually (first_basis hα)
  have h₂ := base_grows.eventually (eventual_forcing (α:=α) hs hδ hx hy hx' hy' hj hσ)
  have h₃ := base_grows.eventually (eventually_gt_atTop (0:ℝ))
  refine (hbad.and_eventually (h₁.and (h₂.and
    (h₃.and (eventually_gt_atTop (0:ℕ)))))).mono ?_
  rintro N ⟨⟨_,_,_,_,hd⟩,hb,he,hL,hN⟩
  refine ⟨hN,hL,?_⟩
  intro n hn
  have hg := hb n hn
  refine ⟨hg,?_⟩
  intro v hv
  apply he _ _ hg v hv
  rw [size_eq hN]
  exact hd

end BeyondBox.SparseSieve
