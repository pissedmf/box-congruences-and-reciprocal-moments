module

public import BeyondBox.TwistParameters.Binding
public import BeyondBox.TwistParameters.Area

/-!
# Sampling local data on angular and residue cells
-/

@[expose] public section

noncomputable section

open Finset Real Filter MeasureTheory
open scoped Classical

namespace BeyondBox.TwistParameters

namespace Binding

variable {V J I Ω : Type*} [Fintype I] [Fintype J] [Nonempty J]
  {F : Form V} {D : Degrees J I} {accepted : ℝ → Finset V}
  {pointHeight : V → J → I → ℝ} {c β L : ℝ}
  {U : Binding Ω F D accepted pointHeight c β}

/-- A representative for each cell at real resolution L. The single
oscillation estimate concerns the angular and finite-place correction terms. -/
structure Samples (U : Binding Ω F D accepted pointHeight c β) where
  θ : ℝ
  E : ℝ
  exponent : 0 < θ ∧ θ ≤ 1/16
  error : 0 ≤ E
  sample : ℝ → Ω → Ω
  change : ∀ L : ℝ, 1 ≤ L → ∀ ω j i,
    |U.G ω j i - U.G (sample L ω) j i| ≤ E * L ^ (-θ)

namespace Samples

variable (S : Samples U)

def margin (L : ℝ) := exp U.B * (S.E * L ^ (-S.θ))

def bracket (L : ℝ) (b : Bool) (ω : Ω) :=
  Polar.edge b (S.margin L) (U.radius (S.sample L ω))

def disk := exp U.B + exp U.B * S.E

lemma close (hL : 1 ≤ L) (ω : Ω) :
    |U.radius ω - U.radius (S.sample L ω)| ≤ S.margin L := by
  have he := S.error
  have hl := zero_le_one.trans hL
  exact D.radius_change U.positive (U.bounded _) (U.bounded _)
    (by positivity) (S.change L hL ω)

lemma order (hL : 1 ≤ L) (ω : Ω) :
    S.bracket L false ω ≤ U.radius ω ∧ U.radius ω ≤ S.bracket L true ω :=
  Polar.edge_order ((Real.exp_pos _).le.trans (U.bounds ω).1) (S.close hL ω)

lemma bounds (hL : 1 ≤ L) (b : Bool) (ω : Ω) :
    0 ≤ S.bracket L b ω ∧ S.bracket L b ω ≤ S.disk := by
  have h := U.bounds (S.sample L ω)
  have hp := (Real.exp_pos _).le.trans h.1
  have he := S.error
  have hl := zero_le_one.trans hL
  have h1 := Real.one_le_rpow hL S.exponent.1.le
  have hm : S.margin L ≤ exp U.B * S.E := by
    unfold margin
    rw [Real.rpow_neg hl, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (div_le_self he h1) (Real.exp_pos _).le
  have hn : 0 ≤ S.margin L := by unfold margin; positivity
  unfold bracket Polar.edge disk
  split
  · exact ⟨by positivity, add_le_add h.2 hm⟩
  · exact ⟨le_max_left _ _, max_le (by positivity) (by linarith [h.2])⟩

lemma change_radius (hL : 1 ≤ L) (b : Bool) (ω : Ω) :
    |S.bracket L b ω - U.radius ω| ≤ 2 * exp U.B * S.E * L ^ (-S.θ) := by
  refine (Polar.edge_dist ((Real.exp_pos _).le.trans (U.bounds ω).1)
    (S.close hL ω) b).trans_eq ?_
  unfold margin
  ring

/-- Exact candidate test before applying the signed divisibility weights. -/
def pass (X L : ℝ) (b : Bool) (s : ℕ) (v : V) :=
  U.scaled X v ≤ S.bracket L b (U.phase v) ∧
    (β * (F.n : ℝ) = 2 → |F.value v| ≤ X * (s : ℝ)^2)

lemma sandwich {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ v, v ∉ U.bad →
      (S.pass X (X ^ δ) false (F.part v) v → v ∈ accepted X) ∧
      (v ∈ accepted X → S.pass X (X ^ δ) true (F.part v) v) := by
  filter_upwards [U.membership, eventually_ge_atTop (1:ℝ)] with X hm hx
  intro v hv
  have he := S.order (one_le_rpow hx hd.le) (U.phase v)
  rw [hm v hv]
  exact ⟨fun h => ⟨h.1.trans he.1, h.2⟩, fun h => ⟨h.1.trans he.2, h.2⟩⟩

end Samples

end Binding

end BeyondBox.TwistParameters
