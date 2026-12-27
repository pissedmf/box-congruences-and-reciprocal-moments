module

public import BeyondBox.TwistRank.Geometric
public import BeyondBox.TwistRank.Counting
public import BeyondBox.TwistRank.Tate
public import BeyondBox.TwistKummer.Main
public import BeyondBox.TwistParameters.Reduction

/-!
# The rank estimate on the fixed geometric elliptic curve
-/

@[expose] public section

noncomputable section

open Filter Asymptotics Finset OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.TwistRank

open TwistKummer (compatiblePairs truncated)

/-- Identification of the primitive parameter domain with the test
vectors up to a fixed finite set of exceptional chart entries. -/
structure WindowPlan {A : Type} (out : ℝ → Finset A) (height : A → ℝ) (b : ℝ) where
  V : Type
  accepted : ℝ → Finset V
  H : V → ℝ
  data : TwistParameters.Reduction accepted H b
  transport : V → A
  injective : Function.Injective transport
  preserves : ∀ v, height (transport v) = H v
  bad : Finset A
  agreement : ∀ᶠ X in atTop, ∀ x, x ∉ bad → (x ∈ out X ↔ x ∈ (accepted X).image transport)

theorem WindowPlan.parameters {A : Type} {out : ℝ → Finset A} {height : A → ℝ} {b : ℝ}
    (W : WindowPlan out height b) : Nonempty (TwistParameters.ParameterData out height b) :=
  W.data.transport W.transport W.injective W.preserves W.bad W.agreement

structure FixedInputs (f : Cubic) (hf : f.discriminant ≠ 0) (n : ℕ) (pos : Bool) (c : ℝ) where
  K : Type
  A : Type
  atlas : Atlas (Model f (n+1) pos) K A ℤ (n+1)
  shape : atlas.shape = modelShape f (n+1) pos
  geometry : TwistKummer.Inputs compatiblePairs (f.good_short hf) (Fin n)
  transport : Transport (arithmeticHeight f hf) c atlas
  specialization : ∀ m, Specialization (arithmeticHeight f hf) m c
    (atlas.chart (atlas.key m)).twist (atlas.test m)
  surfaces : Comparisons compatiblePairs atlas
  local_data : TruncatedHeightInequality → ∀ s : Finset (Model f (n+1) pos),
    ∀ j ∈ s.image (atlas.tag c),
    Nonempty (WindowPlan (atlas.vectors c s j) (atlas.chart j.1).height j.2)

namespace FixedInputs

variable {f : Cubic} {hf : f.discriminant ≠ 0} {n : ℕ} {pos : Bool} {c : ℝ}
    (D : FixedInputs f hf n pos c)

def data (v : TruncatedHeightInequality) :
    RankData compatiblePairs (arithmeticHeight f hf) f n pos c where
  K := D.K
  A := D.A
  atlas := D.atlas
  shape := D.shape
  geometry := by rw [evaluation_eq]; exact D.geometry.geometry
  comparison := comparison_height f hf
  transport := D.transport
  specialization := D.specialization
  surfaces := D.surfaces
  local_data := by
    intro _ s j hj
    obtain ⟨W⟩ := D.local_data v s j hj
    exact W.parameters

variable [NeZero n]
include D

theorem all_ranks (v : TruncatedHeightInequality) (hc : 0 < c) :
    let b := beta (modelShape f (n+1) pos) c
    (0 < b → ∃ a : ℝ, 0 < a ∧ ∃ δ : ℝ, 0 < δ ∧
      (fun X => R f hf (n+1) pos c X - a*X^b) =O[atTop] fun X => X^(b-δ)) ∧
    (b = 0 → ∀ ε : ℝ, 0 < ε → R f hf (n+1) pos c =O[atTop] fun X => X^ε) := by
  have h := (D.data v).all_ranks (truncated v) hc
  exact ⟨fun hb => law_iff.mp (h.positive hb),h.zero⟩

theorem upper (v : TruncatedHeightInequality) (hc : 0 < c) :
    R f hf (n+1) pos c =O[atTop]
      fun X => X ^ min (2*c) (1 / ((n+1:ℕ) + 1 : ℝ)) :=
  (D.data v).upper (truncated v) hc

theorem irreducible {O L k : Type*} [CommRing O]
    [Field L] [Field k] [IsAlgClosed k] [CharP k 2]
    (v : TruncatedHeightInequality) (hc : 0 < c)
    (hT : ∀ t : Model f (n+1) pos, TateAction O L k (n+1) t.shape.genus) :
    R f hf (n+1) pos c =O[atTop] fun X => X ^ min (2*c)
      (1 / (max (n+1+1) ((3*(n+1)+1)/2) : ℕ) : ℝ) :=
  (D.data v).irreducible (truncated v) hc (fun t => (hT t).data)

end FixedInputs
end BeyondBox.TwistRank
