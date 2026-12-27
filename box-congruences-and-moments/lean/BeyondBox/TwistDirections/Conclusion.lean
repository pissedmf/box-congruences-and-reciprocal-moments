module

public import BeyondBox.TwistDirections.Frame

/-!
# Eliminating the auxiliary cutoff and counting directions
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset
open scoped Classical

namespace BeyondBox.TwistDirections

open scoped Topology ENNReal
open BeyondBox.TwistKummer BeyondBox.TwistAsymptotic

/-- The arithmetic decomposition, height comparison and geometric inputs are explicit.
The longer branch uses the uniform square-part estimate. -/
structure DirectionalData {n : ℕ} (J : Finset (Fin n)) (w : ℕ) (K α : ℝ)
    (A : ℝ → ℝ) where
  P : Type
  V : Type
  W : Type
  countable : Countable P
  T : Profiles n P
  Q : ℝ × ℝ → ℝ
  continuous : Continuous Q
  finite : volume (realDomain Q) ≠ ∞
  area_pos : 0 < volume.real (realDomain Q)
  normal : volume.real (realDomain Q) * T.ca = 2 * w * K
  long : Bool
  short : long = false → α ≤ 1/88
  C : ℝ
  E : ℝ
  z : ℝ
  pos : 0 < C
  primitive : z ∈ Set.Icc (0:ℝ) 1
  height : V → ℝ
  square : V → ℝ
  box : long = true → BoxBound height square
  frames : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ X in atTop,
    Nonempty (Frame T J W height square Q long α η X C E z (A X) (X^(lossExp η)))

theorem two_limits {u : ℝ → ℝ} {g r : ℝ → ℝ → ℝ} {b c : ℝ → ℝ} {t : ℝ}
    (ht : Tendsto b (𝓝[>] 0) (𝓝 t)) (hc : Tendsto c (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ η in 𝓝[>] (0:ℝ),
      Tendsto (g η) atTop (𝓝 (b η)) ∧ Tendsto (r η) atTop (𝓝 (c η)) ∧
      ∀ᶠ X in atTop, |u X - g η X| ≤ r η X) : Tendsto u atTop (𝓝 t) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hl := ht.sub hc
    rw [sub_zero] at hl
    obtain ⟨η,⟨hg,hr,he⟩,hη⟩ := (h.and (hl.eventually (lt_mem_nhds ha))).exists
    filter_upwards [he, (hg.sub hr).eventually (lt_mem_nhds hη)] with X hX hX'
    linarith [(abs_le.mp hX).1]
  · have hl := ht.add hc
    rw [add_zero] at hl
    obtain ⟨η,⟨hg,hr,he⟩,hη⟩ := (h.and (hl.eventually (gt_mem_nhds ha))).exists
    filter_upwards [he, (hg.add hr).eventually (gt_mem_nhds hη)] with X hX hX'
    linarith [(abs_le.mp hX).2]

variable {n : ℕ} {J : Finset (Fin (n+1))} {w : ℕ} {K α : ℝ} {A : ℝ → ℝ}

namespace DirectionalData

variable (D : DirectionalData J w K α A)

def approximant (η X : ℝ) :=
  volume.real (realWindow D.Q η) *
    (D.T.prefactor J (4*α) η X / Real.log X ^ (n+1))

def remainder (η X : ℝ) :=
  ((9 : ℝ) / Real.log X ^ (n+1) +
    3 * (majorMass D.T J α η X / Real.log X ^ (n+1))) / X^(lossExp η) +
    archCost D.C * (D.T.boundary J (4*α) η X / Real.log X ^ (n+1))

def approximantLimit (η : ℝ) :=
  volume.real (realWindow D.Q η) * (D.T.ca * volume.real (inner J (4*α) η))

def remainderLimit (η : ℝ) :=
  archCost D.C * Profiles.boundaryVolume J (4*α) D.T.cb η

theorem fixed (η : ℝ) (hη : 0 < η) (hη' : η < 1) :
    Tendsto (D.approximant η) atTop (𝓝 (D.approximantLimit η)) ∧
    Tendsto (D.remainder η) atTop (𝓝 (D.remainderLimit η)) := by
  have : Countable D.P := D.countable
  refine ⟨(D.T.main_limit J hη).const_mul _, ?_⟩
  have hg := D.T.select_limit J (L := 4*α-2*η) (c := 1/4-η) D.T.major
    (show 0 < η/20 by positivity)
  have h0 : Tendsto (fun X : ℝ => 9 / Real.log X ^ (n+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (Nat.succ_ne_zero n)).comp Real.tendsto_log_atTop)
  have hm := tendsto_rpow_atTop (show 0 < lossExp η by unfold lossExp; positivity)
  have hh := ((h0.add (hg.const_mul 3)).div_atTop hm).add
    ((D.T.boundary_limit J (L := 4*α) hη hη').const_mul (archCost D.C))
  rw [zero_add] at hh
  exact hh

theorem normalized (hα : 0 < α) (hα' : α ≤ 1/8) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ X in atTop,
      |2 * A X / mainScale (n+1) X - D.approximant η X| ≤ D.remainder η X := by
  filter_upwards [D.frames, Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with η hF hi
  obtain ⟨hη,hη'⟩ := hi
  have he : 0 < lossExp η := by unfold lossExp; positivity
  have hm (R : ℝ) := (tendsto_rpow_atTop he).eventually (eventually_ge_atTop R)
  have hb : ∀ᶠ X : ℝ in atTop, D.long = true → BoxControl D.height D.square (X^2)
      (X^(lossExp η)) := by
    by_cases h : D.long = true
    · exact (box_control (D.box h) he).mono fun _ hx _ => hx
    exact Eventually.of_forall fun _ hx => (h hx).elim
  filter_upwards [hF, eventually_margins hα hα' D.short hη hη', hb, hm D.E,
    hm (volume.real (realWindow D.Q η)), hm zetaThreeHalves, hm ((η⁻¹)^2),
    D.T.interior_height (J := J) hη hα D.E,
    D.T.exterior_height (J := J) (L := 4*α) hη D.pos]
    with X hG hM hb' hE hv hZ hr hw hf
  obtain ⟨G⟩ := hG
  have hx := hM.xpos
  have hx0 : 0 < X := by linarith
  have hs := G.comparison hM rfl D.primitive hη hη' hα' D.pos hE hv hZ hr hb' hw hf
  have hlog := Real.log_pos hx
  have hscale := mainScale_pos (n+1) hx
  have hc := div_le_div_of_nonneg_right hs hscale.le
  rw [← abs_of_pos hscale, ← abs_div] at hc
  rw [abs_of_pos hscale] at hc
  unfold approximant remainder
  convert hc using 1
  · congr 1
    unfold mainScale
    field_simp
  · unfold mainScale
    field_simp

end DirectionalData

end BeyondBox.TwistDirections
