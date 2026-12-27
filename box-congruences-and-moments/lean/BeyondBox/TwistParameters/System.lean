module

public import BeyondBox.TwistParameters.Places
public import BeyondBox.TwistParameters.Accepted
public import BeyondBox.TwistParameters.Sectors

/-!
# Producing the binding hypotheses from local duplication data
-/

@[expose] public section

noncomputable section

open Finset Real Filter Topology
open scoped Classical

namespace BeyondBox.TwistParameters

/-- W labels the infinite place and the finitely many bad finite places.
The initial local norms split into a normalized term and a homogeneous
slope. The last inequalities are the oscillation and iterated Lipschitz
bounds on a cell. They precede taking any duplication limits. -/
structure LocalSystem {V J I : Type*} (Ω W : Type*) [Fintype W]
    (D : Degrees J I) (u : V → J → I → ℝ) where
  x : V → ℝ
  phase : V → Ω
  initial : Ω → J → I → W → ℝ
  defect : Ω → J → I → W → ℕ → ℝ
  A : V → J → I → W → ℕ → ℝ
  slope : J → I → W → ℝ
  start : ∀ v j i w, A v j i w 0 =
    initial (phase v) j i w + slope j i w * x v
  degree : ∀ j i, ∑ w, slope j i w = (D.degree j i : ℝ)
  step : ∀ v j i w k,
    A v j i w (k+1) = 4 * A v j i w k + defect (phase v) j i w k
  height : ∀ v j i, Tendsto (fun k : ℕ => ((1:ℝ)/4)^k * (∑ w, A v j i w k))
    atTop (𝓝 (2*u v j i))
  a : ℝ
  C : ℝ
  lipschitz : 1 ≤ a
  positive : 0 ≤ C
  start_bound : ∀ ω j i w, |initial ω j i w| ≤ C
  defect_bound : ∀ ω j i w k, |defect ω j i w k| ≤ C
  sample : ℝ → Ω → Ω
  start_change : ∀ L : ℝ, 1 ≤ L → ∀ ω j i w,
    |initial ω j i w - initial (sample L ω) j i w| ≤ C * L⁻¹
  defect_change : ∀ L : ℝ, 1 ≤ L → ∀ ω j i w k,
    |defect ω j i w k - defect (sample L ω) j i w k| ≤ C * (a^k * L⁻¹)

namespace LocalSystem

variable {V J I Ω W : Type*} [Fintype W] {D : Degrees J I} {u : V → J → I → ℝ}
  (L : LocalSystem Ω W D u)

def G (ω : Ω) (j : J) (i : I) :=
  Green.correction (L.initial ω j i) (L.defect ω j i)

lemma formula (v : V) (j : J) (i : I) :
    2*u v j i = (D.degree j i : ℝ)*L.x v + L.G (L.phase v) j i :=
  Green.canonical (L.A v j i) (L.defect (L.phase v) j i) (L.initial (L.phase v) j i)
    (L.slope j i) (L.start v j i) (L.degree j i) (L.step v j i)
    (L.defect_bound (L.phase v) j i) (L.height v j i)

variable {U : Arithmetic V} {c β : ℝ} {good : V → J → Prop} {bad : Finset V}

def binding (hp : U.Pointwise) (hb : 0 < β) (hn : β * (U.n : ℝ) ≤ 2)
    (hc : (D.m : ℝ)*β = 4*c) (hh : ∀ v, U.height v ≤ exp (L.x v))
    (hg : ∀ v, v ∉ bad → ∀ j, good v j) :
    Binding Ω U.form D (U.vectors hp good u c) u c β :=
  U.binding hp D L.x L.phase L.G (B := Fintype.card W * (L.C+L.C/3)) hb hn hc hh
    (by have := L.positive; positivity)
    (fun ω j i => Green.bounded (L.start_bound ω j i) (L.defect_bound ω j i))
    L.formula hg

/-- The finite-place partition and the angular partition may use the same
resolution even when their Lipschitz constants differ. -/
theorem samples [Fintype I] [Fintype J] [Nonempty J]
    (hp : U.Pointwise) (hb : 0 < β) (hn : β * (U.n : ℝ) ≤ 2)
    (hc : (D.m : ℝ)*β = 4*c) (hh : ∀ v, U.height v ≤ exp (L.x v))
    (hg : ∀ v, v ∉ bad → ∀ j, good v j) :
    Nonempty (Binding.Samples (L.binding hp hb hn hc hh hg)) := by
  obtain ⟨r, hr, _, hq⟩ := Green.exponent L.lipschitz
  let θ := min r (1/16)
  have ht : 0 < θ := lt_min hr (by norm_num)
  have hu : θ ≤ 1/16 := min_le_right _ _
  have h4 := (Real.rpow_le_rpow_of_exponent_le L.lipschitz
    (show θ ≤ r from min_le_left _ _)).trans_lt hq
  have hC := L.positive
  have ha := zero_le_one.trans L.lipschitz
  have h0 : 0 < 1-L.a^θ/4 := by linarith
  refine ⟨{
    θ := θ
    E := Fintype.card W * (2*L.C + (2*L.C/4) * (1-L.a^θ/4)⁻¹)
    exponent := ⟨ht, hu⟩
    error := by positivity
    sample := L.sample
    change := ?_
  }⟩
  intro R hR ω j i
  have hR0 := zero_le_one.trans hR
  have hcost : L.C ≤ 2*L.C := by linarith
  refine Green.sampled (d := R⁻¹) (a := L.a) (C := 2*L.C) (θ := θ)
    (x := L.initial ω j i) (y := L.initial (L.sample R ω) j i)
    (u := L.defect ω j i) (v := L.defect (L.sample R ω) j i)
    (by positivity) (by positivity) le_rfl L.lipschitz ht (by linarith) h4
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w
    refine (abs_sub _ _).trans ?_
    linarith [L.start_bound ω j i w, L.start_bound (L.sample R ω) j i w]
  · exact fun w => (L.start_change R hR ω j i w).trans
      (mul_le_mul_of_nonneg_right hcost (by positivity))
  · exact fun w k => (L.defect_bound _ _ _ w k).trans hcost
  · exact fun w k => (L.defect_bound _ _ _ w k).trans hcost
  · intro w k
    refine (abs_sub _ _).trans ?_
    linarith [L.defect_bound ω j i w k, L.defect_bound (L.sample R ω) j i w k]
  · exact fun w k => (L.defect_change R hR ω j i w k).trans
      (mul_le_mul_of_nonneg_right hcost (by positivity))

end LocalSystem

end BeyondBox.TwistParameters
