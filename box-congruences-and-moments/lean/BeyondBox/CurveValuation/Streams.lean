module

public import BeyondBox.CurveValuation.Realize

/-!
# Limit valuations attached to all bounded families of discs
-/

@[expose] public section

noncomputable section

open Filter Polynomial Finset BeyondBox.Size BeyondBox.Discs
open scoped Classical Topology

namespace BeyondBox.CurveValuation

open Stage Gauge

variable {ι : Type} {U : Stream ι} {T : Tape U} {K : Subfield U.Limit}

namespace Plan

variable (A : Plan T K)

include A in
/-- Every family of uniformly bounded cost produces a single order on all
the chosen rational expressions. -/
theorem stream {D : Value K} (hd : (primary T K).Reads D) {x : K} (hx : x ≠ 0) :
    ∃ (M : Stage ι K → Marks) (C : ℝ),
      (∀ᶠ s in l U K, ∑ j, (M s).w j ≤ C) ∧
      Tendsto (fun s => (M s).value) (l U K) (𝓝 (D.v x)) ∧
      ∀ d : ∀ s, (M s).Disc, ∀ B : ℝ, (∀ᶠ s in l U K, (d s).cost ≤ B) →
        ∃ (P : Gauge T K) (V : Value K), P.Reads V ∧
          Tendsto (fun s => (d s).change) (l U K) (𝓝 (V.v x)) ∧
          Tendsto (fun s => (d s).loss) (l U K) (𝓝 P.loss) := by
  choose M hm hv hg using A.realize x
  refine ⟨M,10+4*A.size x,?_,?_,?_⟩
  · filter_upwards [A.mass x] with s hs
    rwa [hm]
  · exact (hd.terms hx (A.denominator x) (A.ratio x)
      (primary_good K (A.numerator hx)) (primary_good K (A.denominator x))).congr'
        (Eventually.of_forall fun s => (hv s).symm)
  intro d B hB
  choose Q hQ hl he hh using fun s => hg s (d s)
  obtain ⟨r,hr⟩ := compact_limit (ultra U K) (fun s => slope T s (Q s)) B
    (hB.mono fun s hs => (hQ s).trans hs)
  let P : Gauge T K := ⟨Q,r,hr⟩
  have good (y : K) (b : Bool) (hn : T.decode (A.p y b) ≠ 0) :
      ∃ a, P.Good (A.p y b) a := by
    apply Gauge.bounded (B := B / A.fee y) hn
    filter_upwards [contains U y,hB] with s hy hs
    exact (hh s y hy b).trans (div_le_div_of_nonneg_right hs (A.pos y).le)
  have hcov : P.Covered K := by
    intro y hy
    obtain ⟨a,ha⟩ := good y false (A.numerator hy)
    obtain ⟨b,hb⟩ := good y true (A.denominator y)
    exact ⟨_,_,a,b,A.denominator y,A.ratio y,ha,hb⟩
  obtain ⟨V,hV⟩ := Gauge.induce hcov
  refine ⟨P,V,hV,?_,P.falling.congr' (Eventually.of_forall fun s => hl s)⟩
  exact (hV.terms hx (A.denominator x) (A.ratio x)
    (good x false (A.numerator hx)) (good x true (A.denominator x))).congr'
      (Eventually.of_forall fun s => (he s).symm)

end Plan

end BeyondBox.CurveValuation
