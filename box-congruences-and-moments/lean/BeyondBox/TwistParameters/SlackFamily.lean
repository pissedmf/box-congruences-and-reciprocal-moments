module

public import BeyondBox.TwistParameters.Box
public import BeyondBox.TwistParameters.Slack

/-!
# The complete slack-height reduction
-/

@[expose] public section

noncomputable section

open Finset Real Filter Asymptotics
open scoped Classical

namespace BeyondBox.TwistParameters

/-- The first tuple below can be any one slack tuple. Other tuples may
succeed as well. All accepted vectors must obey the absolute twist bound. -/
structure SlackFamily {V I : Type*} (F : Form V) (accepted : ℝ → Finset V)
    (pointHeight : V → I → ℝ) (c β : ℝ) where
  m : ℝ
  B : ℝ
  C : ℝ
  volume : ℝ
  bad : Finset V
  strata : Strata
  exponent : 0 < β
  transition : β * (F.n : ℝ) = 2
  degree : 0 < m
  slack : m * β < 4*c
  cost : 0 < C
  high : TwistKummer.HighTail F.n F.height F.twist
  valid : ∀ X, ∀ v ∈ accepted X, F.twist v ≤ X
  upper : ∀ v i, 2 * pointHeight v i ≤ m * log (F.height v) + B
  sufficient : ∀ X v, v ∉ bad → F.twist v ≤ X →
    (∀ i, pointHeight v i ≤ c * log X) → v ∈ accepted X
  full : ∀ t : ℕ, strata.integral t =
    strata.mass t * (volume * (t : ℝ) ^ (4/(F.n : ℝ)))
  regions : ∀ δ : ℝ, 0 < δ → δ ≤ (4*c - m*β)/m → ∀ᶠ X : ℝ in atTop,
    ∃ A : ℕ → ℝ,
      (∀ s : ℕ, 0 < s → |A s| ≤ strata.cap * (s : ℝ) ^ (4/(F.n : ℝ))) ∧
      (∀ t : ℕ, 0 < t →
        |A t - volume * (t : ℝ) ^ (4/(F.n : ℝ))| ≤
          strata.cap * (t : ℝ) ^ (4/(F.n : ℝ)) *
            min 1 (ratio F.n (X ^ δ) t ^ (F.n-2))) ∧
      F.Tiled β δ X C 8 (fun s v => |F.value v| ≤ X * (s : ℝ)^2)
        (fun s t => strata.mass t * A s)

namespace SlackFamily

variable {V I : Type*} {F : Form V} {accepted : ℝ → Finset V}
  {pointHeight : V → I → ℝ} {c β : ℝ} (U : SlackFamily F accepted pointHeight c β)

def parameters : ParameterData accepted F.height β :=
  F.parameters (D := U.strata) (bad := U.bad) (θ := 1/16) (κ := 8)
    U.exponent U.cost (by norm_num) ⟨by norm_num, le_rfl⟩
    (div_pos (sub_pos.mpr U.slack) U.degree)
    (slack_high U.high U.exponent U.transition U.valid) (by
      intro δ hd hδ
      have hs : U.m * (β/2 + δ/4) < 2*c := by
        linarith [(le_div_iff₀ U.degree).mp hδ, U.slack]
      filter_upwards [U.regions δ hd hδ, slack_tests F.hpos U.upper U.degree.le hs,
        eventually_ge_atTop (1 : ℝ)] with X hgeo htest hX
      obtain ⟨A, ha, htail, hgrid⟩ := hgeo
      exact ⟨{
        pass := fun _ s v => |F.value v| ≤ X * (s : ℝ)^2
        volume := fun _ s t => U.strata.mass t * A s
        inner := fun v hv hb h => U.sufficient X v hb
          ((form_cut (F.nonzero v) (F.factor v)).mpr h) (htest v hv)
        outer := fun v _ _ hv => (form_cut (F.nonzero v) (F.factor v)).mp (U.valid X v hv)
        approx := fun _ => Approx.slack F.degree (Real.one_le_rpow hX hd.le)
          U.full ha htail
        tiled := fun _ => hgrid
      }⟩)

/-- The explicit slack coefficient includes all primitive local residue costs. -/
def coefficient :=
  U.volume * ∑' s : ℕ, (s : ℝ) ^ (4 / (F.n:ℝ)) *
    (∑' k, mob k * U.strata.rho (s*k))

lemma coefficient_eq : U.coefficient = U.strata.constant := by
  unfold coefficient
  symm
  exact U.strata.slack_constant fun t => by rw [U.full]; ring

theorem asymptotic : 0 < U.coefficient ∧ ∃ η : ℝ, 0 < η ∧
    (fun X : ℝ => ((accepted X).card : ℝ) - U.coefficient * X ^ β)
      =O[atTop] (fun X => X ^ (β - η)) := by
  rw [U.coefficient_eq]
  exact ⟨U.strata.constant_pos, U.parameters.asymptotic⟩

end SlackFamily

end BeyondBox.TwistParameters
