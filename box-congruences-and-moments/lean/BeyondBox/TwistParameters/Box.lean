module

public import BeyondBox.TwistParameters.Law
public import BeyondBox.TwistParameters.Heights
public import BeyondBox.TwistParameters.Grid

/-!
# From a binary form on primitive vectors to the abstract parameter law
-/

@[expose] public section

noncomputable section

open Finset Real Filter Asymptotics
open scoped Classical

namespace BeyondBox.TwistParameters

/-- V indexes the primitive vectors away from the zero divisor, with any
required sign restriction already imposed. The factorization is that of
the absolute value. -/
structure Form (V : Type*) where
  n : ℕ
  degree : 6 ≤ n
  height : V → ℝ
  value : V → ℝ
  part : V → ℕ
  twist : V → ℝ
  growth : ℝ
  hpos : ∀ v, 0 < height v
  nonzero : ∀ v, 0 < part v
  twist_min : ∀ v, 1 ≤ twist v
  factor : ∀ v, |value v| = twist v * (part v : ℝ)^2
  growth_pos : 0 ≤ growth
  homogeneous : ∀ v, |value v| ≤ growth * height v ^ n
  box : ℝ → Finset V
  mem : ∀ v P, v ∈ box P ↔ height v ≤ P
  squares : TwistKummer.BoxBound height (fun v => (part v : ℝ))

namespace Form

variable {V : Type*} (F : Form V) {X β δ : ℝ}

def power (β : ℝ) := 1 + (β/2 + 1/4) * (F.n : ℝ)

lemma part_bound (hX : 1 ≤ X) (hG : F.growth ≤ X) (hd : δ ≤ 1)
    (v : V) (hv : F.height v ≤ X ^ (β/2+δ/4)) :
    (F.part v : ℝ) ≤ X ^ (F.power β) := by
  have hx := zero_lt_one.trans_le hX
  have ht : 1 ≤ (F.part v : ℝ) := by exact_mod_cast F.nonzero v
  have hh := hv.trans (Real.rpow_le_rpow_of_exponent_le hX
    (show β/2+δ/4 ≤ β/2+1/4 by linarith))
  calc
    _ ≤ (F.part v : ℝ)^2 := by nlinarith
    _ ≤ |F.value v| := by
      rw [F.factor]
      exact le_mul_of_one_le_left (sq_nonneg _) (F.twist_min _)
    _ ≤ _ := F.homogeneous _
    _ ≤ X * (X ^ (β/2+1/4)) ^ F.n :=
      mul_le_mul hG (pow_le_pow_left₀ (F.hpos v).le hh _) (pow_nonneg (F.hpos v).le _) hx.le
    _ = X ^ (F.power β) := by
      conv_rhs => rw [power, Real.rpow_add hx, Real.rpow_one, Real.rpow_mul_natCast hx.le]

/-- Ordinary integer point data for a fixed sign, candidate, and bracket. -/
def Tiled (β δ X C κ : ℝ) (f : ℕ → V → Prop) (g : ℕ → ℕ → ℝ) : Prop :=
  ∀ e ∈ cuts (X ^ δ),
    ∃ G : Plane.Grid (F.box (X ^ (β/2+δ/4))) F.part f g e (X ^ β)
      (X ^ (β/2+δ/4)) C, (G.cells.card : ℝ) ≤ C * (X ^ δ) ^ κ

/-- The actual realization with bracket memberships, disjoint real sectors,
and unrenormalized area integrals on the exact local strata. -/
structure Brackets (D : Strata) (accepted bad : Finset V) (β δ X C κ θ : ℝ) where
  pass : Bool → ℕ → V → Prop
  volume : Bool → ℕ → ℕ → ℝ
  inner : ∀ v, F.height v ≤ X ^ (β/2+δ/4) → v ∉ bad → pass false (F.part v) v →
    v ∈ accepted
  outer : ∀ v, F.height v ≤ X ^ (β/2+δ/4) → v ∉ bad → v ∈ accepted →
    pass true (F.part v) v
  approx : ∀ b, Approx D (volume b) (X ^ δ) θ
  tiled : ∀ b, F.Tiled β δ X C κ (pass b) (volume b)

/-- Both choices of real regions feed the same vector count. -/
def parameters {accepted : ℝ → Finset V} {D : Strata} {bad : Finset V} {C κ θ r : ℝ}
    (hb : 0 < β) (hc : 0 < C) (hk : 0 ≤ κ) (ht : 0 < θ ∧ θ ≤ 1/16)
    (hr : 0 < r) (hh : HeightSaving accepted F.height β)
    (hw : ∀ δ : ℝ, 0 < δ → δ ≤ r → ∀ᶠ X in atTop,
      Nonempty (F.Brackets D (accepted X) bad β δ X C κ θ)) :
    ParameterData accepted F.height β where
  bad := bad
  part := F.part
  strata := D
  A := F.power β
  θ := θ
  κ := κ
  C := C
  margin := min 1 r
  exponent := hb
  growth := by unfold power; positivity
  regularity := ht
  complexity := hk
  cost := hc
  margin_pos := lt_min zero_lt_one hr
  squares := F.squares
  high := hh
  windows := by
    intro δ hd hδ
    filter_upwards [hw δ hd (hδ.trans (min_le_right _ _)), eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop F.growth] with X hwin hX hG
    obtain ⟨W⟩ := hwin
    have hx := zero_le_one.trans hX
    exact ⟨{
      box := F.box (X ^ (β/2+δ/4))
      pass := W.pass
      volume := W.volume
      size := fun v hv => (F.mem _ _).mp hv
      positive := fun v _ => F.nonzero v
      growth := fun v hv => F.part_bound hX hG (hδ.trans (min_le_left _ _)) v
        ((F.mem _ _).mp hv)
      cover := fun v _ hv => (F.mem _ _).mpr hv
      inner := fun v hv => W.inner v ((F.mem _ _).mp hv)
      outer := fun v hv => W.outer v ((F.mem _ _).mp hv)
      approx := W.approx
      regions := by
        intro b e he
        obtain ⟨G, hg⟩ := W.tiled b e he
        exact G.tiling hc.le (by positivity) hg
    }⟩

end Form

end BeyondBox.TwistParameters
