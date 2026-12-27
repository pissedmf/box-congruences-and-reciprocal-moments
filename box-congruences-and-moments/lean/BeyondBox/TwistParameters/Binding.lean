module

public import BeyondBox.TwistParameters.Box
public import BeyondBox.TwistParameters.Radius

/-!
# Binding canonical heights and the twist transition
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.TwistParameters

/-- Common maximal degree and angular Green functions for a finite union
of tuples. The coordinate x is the log Euclidean norm. -/
structure Binding {V J I : Type*} (Ω : Type*) (F : Form V) (D : Degrees J I)
    (accepted : ℝ → Finset V) (pointHeight : V → J → I → ℝ) (c β : ℝ) where
  B : ℝ
  x : V → ℝ
  phase : V → Ω
  G : Ω → J → I → ℝ
  bad : Finset V
  exponent : 0 < β
  transition : β * (F.n : ℝ) ≤ 2
  binding : (D.m : ℝ) * β = 4*c
  norm : ∀ v, F.height v ≤ exp (x v)
  positive : 0 ≤ B
  bounded : ∀ ω j i, |G ω j i| ≤ B
  canonical : ∀ v j i,
    2 * pointHeight v j i = (D.degree j i : ℝ) * x v + G (phase v) j i
  necessary : ∀ X, ∀ v ∈ accepted X, F.twist v ≤ X ∧
    ∃ j, ∀ i, pointHeight v j i ≤ c * log X
  sufficient : ∀ X v, v ∉ bad → F.twist v ≤ X →
    (∃ j, ∀ i, pointHeight v j i ≤ c * log X) → v ∈ accepted X

namespace Binding

variable {V J I Ω : Type*} {F : Form V} {D : Degrees J I} {accepted : ℝ → Finset V}
  {pointHeight : V → J → I → ℝ} {c β X : ℝ}
  (U : Binding Ω F D accepted pointHeight c β)

def scaled (X : ℝ) (v : V) := exp (U.x v - β/2 * log X)

variable [Fintype I] [Fintype J] [Nonempty J]

def radius (ω : Ω) := D.radius (U.G ω)

lemma bounds (ω : Ω) : exp (-U.B) ≤ U.radius ω ∧ U.radius ω ≤ exp U.B :=
  D.radius_bounds U.positive (U.bounded _)

lemma tests : ∀ᶠ X : ℝ in atTop, ∀ v,
    (∃ j, ∀ i, pointHeight v j i ≤ c * log X) ↔
      U.scaled X v ≤ U.radius (U.phase v) := by
  have hp : 0 < β/2 := half_pos U.exponent
  filter_upwards [Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (((D.m : ℝ) * U.B + U.B)/(β/2)))] with X hX
  intro v
  have ht : (D.m : ℝ) * U.B + U.B ≤ β/2 * log X := by
    rw [mul_comm (β/2)]
    exact (div_le_iff₀ hp).mp hX
  have hu : (D.m : ℝ) * (β/2 * log X) = 2 * (c * log X) := by
    linarith [congrArg (fun z : ℝ => z * log X) U.binding]
  rw [scaled, radius, ← D.criterion U.positive (U.bounded _) ht]
  simp only [← U.canonical, hu, mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 by norm_num)]

lemma height (hX : 0 < X) {v : V} (hr : U.scaled X v ≤ U.radius (U.phase v)) :
    F.height v ≤ exp U.B * X ^ (β/2) := by
  have he := hr.trans (U.bounds _).2
  rw [scaled, Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at he
  rw [Real.rpow_def_of_pos hX, mul_comm (log X)]
  exact (U.norm _).trans he

include U in
theorem high : HeightSaving accepted F.height β := by
  apply binding_high (B := exp U.B)
  filter_upwards [U.tests, eventually_gt_atTop (0 : ℝ)] with X htest hx
  intro v hv
  exact U.height hx ((htest v).mp (U.necessary X v hv).2)

/-- At equality the form cutoff remains in the scaled region. Below equality
it follows from the height bound alone. -/
theorem twist_test : ∀ᶠ X : ℝ in atTop, ∀ v,
    U.scaled X v ≤ U.radius (U.phase v) →
      (F.twist v ≤ X ↔ (β * (F.n : ℝ) = 2 →
        |F.value v| ≤ X * (F.part v : ℝ)^2)) := by
  rcases U.transition.eq_or_lt with he | hl
  · refine Eventually.of_forall fun X v _ => ?_
    exact ⟨fun h _ => (form_cut (F.nonzero v) (F.factor v)).mp h,
      fun h => (form_cut (F.nonzero v) (F.factor v)).mpr (h he)⟩
  filter_upwards [strict_cut hl (F.growth * exp U.B ^ F.n),
    eventually_gt_atTop (0 : ℝ)] with X hu hx
  intro v hr
  refine ⟨fun _ he => (hl.ne he).elim, fun _ => hu _ _ _ (F.nonzero v) (F.factor v) ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact (F.homogeneous v).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (F.hpos v).le (U.height hx hr) _) F.growth_pos)

theorem membership : ∀ᶠ X : ℝ in atTop, ∀ v, v ∉ U.bad →
    (v ∈ accepted X ↔ U.scaled X v ≤ U.radius (U.phase v) ∧
      (β * (F.n : ℝ) = 2 → |F.value v| ≤ X * (F.part v : ℝ)^2)) := by
  filter_upwards [U.tests, U.twist_test] with X htest htw
  intro v hb
  constructor
  · intro hv
    obtain ⟨ht, hp⟩ := U.necessary _ _ hv
    have hr := (htest v).mp hp
    exact ⟨hr, (htw v hr).mp ht⟩
  · rintro ⟨hr, hf⟩
    exact U.sufficient _ _ hb ((htw v hr).mpr hf) ((htest v).mpr hr)

end Binding

end BeyondBox.TwistParameters
