module

public import BeyondBox.SparseSieve.Literal
public import BeyondBox.SparseSieve.Shared

/-!
# Synthesis lines 1573–1597, simultaneous signed biases at exponent 11/10
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real Filter MultiplierMoment BeyondBox.Pairs.PrimeBins

/-- A fixed rectangle, sign and multiplier force a common bias across
a family counted by distinct denominators. Read the size refinement
`Q=P^(39.9+o(1))` in `first_scale`. -/
theorem synthesis (hl : LowerSieve) (hu : UpperSieve) (hm : Mertens)
    {α s : ℝ} (hα : ExponentTwo α) (hs : 0 < s) (hf : ¬ PairAsymptotic α s) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ≤ 2 ∧ y ≤ 2 ∧
      ∃ j ∈ multipliers, ∃ σ ∈ signs, ∃ c₁ : ℝ, 0 < c₁ ∧
      ∃ᶠ N : ℕ in atTop, 0 < N ∧ ∃ n : ℕ, First α (base N) n ∧
        let L := base N
        let r := α.convergent n
        let b := α.convergent (n+1)
        let G := family r.den b.den (mag L 8.9) (mag L 7.48)
        Basis α L r b ∧ mag L 17.8 / (10000*L) ≤ ((G.image (form r.den b.den)).card:ℝ) ∧
        ∀ v ∈ G,
          let Q := form r.den b.den v
          let A := numer r.num b.num v
          IsCoprime (j*A) (Q:ℤ) ∧
            c₁ ≤ (σ:ℝ)*P Q (j*A) ⌊x*N⌋₊ ⌊y*N⌋₊ (targetN N s Q) := by
  obtain ⟨x,y,hx,hy,hx',hy',j,hj,σ,hσ,c₁,hc,hbad⟩ :=
    prescribed_center hl hu hm hα hs (mt (pair_asymptotic_iff hs).mpr hf)
  refine ⟨x,y,hx,hy,hx',hy',j,hj,σ,hσ,c₁,hc,hbad.mono ?_⟩
  rintro N ⟨hN,n,hn,h⟩
  refine ⟨hN,n,hn,h.basis,?_,?_⟩
  · rw [h.distinct]
    exact h.many
  · intro v hv
    have he := h.all v hv
    exact ⟨he.2.2.1,he.original hN⟩

end BeyondBox.SparseSieve
