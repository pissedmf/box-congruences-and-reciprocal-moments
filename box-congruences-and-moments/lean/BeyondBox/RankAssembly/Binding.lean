module

public import BeyondBox.RankAssembly.Rates
public import BeyondBox.RankGrid.Presentation
public import BeyondBox.TwistParameters.System

/-!
# Binding heights from normalized duplication data
-/

@[expose] public section

noncomputable section

open Finset Real MeasureTheory BeyondBox.TwistRank BeyondBox.TwistParameters
open scoped Classical

namespace BeyondBox.RankAssembly.Packet

variable {E : Cubic} {r : ℕ} {pos : Bool} {K A : Type}
    {L : Charts E r pos K A} {c : ℝ} {s : Finset (Model E r pos)} {j : K × ℝ}
    (P : Packet L c s j)


variable [Nonempty P.J] {Ω W : Type} [Fintype W]
    {hL : L.shape = modelShape E r pos} {hc : 0 < c} {h : ¬ P.Slack}
    (T : LocalSystem Ω W (P.degrees hL hc h) P.point)
    (radial : ∀ w : P.V, exp (T.x w) = RankGrid.rho (RankGrid.embed w.val))
    (hr : 2 ≤ r) (p : RankGrid.Density P.f P.n pos)

def bound (T : LocalSystem Ω W (P.degrees hL hc h) P.point)
    (radial : ∀ w : P.V, exp (T.x w) = RankGrid.rho (RankGrid.embed w.val))
    (hr : 2 ≤ r) (p : RankGrid.Density P.f P.n pos) : Binding Ω (RankGrid.base (P.six hr) p) (P.degrees hL hc h)
    P.accepted P.point c j.2 where
  B := Fintype.card W * (T.C + T.C/3)
  x := T.x
  phase := T.phase
  G := T.G
  bad := P.bad
  exponent := P.positive hc
  transition := P.transition hL hr
  binding := P.binding hL h (Classical.arbitrary P.J)
  norm := fun w => by
    rw [radial]
    have hb := RankGrid.coor (RankGrid.embed w.val)
    exact max_le hb.1 hb.2
  positive := by have := T.positive; positivity
  bounded := fun ω b i => Green.bounded (T.start_bound ω b i) (T.defect_bound ω b i)
  canonical := T.formula
  necessary := fun _ _ hw => (P.exact_test.mp hw).2
  sufficient := fun _ _ hbad hx hi => P.exact_test.mpr ⟨hbad,hx,hi⟩

/-- Retain the same sample map as the finite residue partition. -/
theorem sampled :
    ∃ S : Binding.Samples (P.bound T radial hr p), S.sample = T.sample := by
  obtain ⟨a,ha,_,ha'⟩ := Green.exponent T.lipschitz
  let θ := min a (1/16)
  have ht : 0 < θ := lt_min ha (by norm_num)
  have hu : θ ≤ 1/16 := min_le_right _ _
  have hq := (Real.rpow_le_rpow_of_exponent_le T.lipschitz
    (show θ ≤ a from min_le_left _ _)).trans_lt ha'
  have hC := T.positive
  have h0 : 0 < 1 - T.a^θ/4 := by linarith
  refine ⟨{
    θ := θ
    E := Fintype.card W * (2*T.C + (2*T.C/4) * (1-T.a^θ/4)⁻¹)
    exponent := ⟨ht,hu⟩
    error := by positivity
    sample := T.sample
    change := ?_ },rfl⟩
  intro R hR ω b i
  have hR0 := zero_le_one.trans hR
  have hk : T.C ≤ 2*T.C := by linarith
  have hx : 0 ≤ T.a := zero_le_one.trans T.lipschitz
  let w := T.sample R ω
  refine Green.sampled (d := R⁻¹) (a := T.a) (C := 2*T.C) (θ := θ)
    (x := T.initial ω b i) (y := T.initial w b i)
    (u := T.defect ω b i) (v := T.defect w b i)
    (by positivity) (by positivity) le_rfl T.lipschitz ht (by linarith) hq
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun l => (abs_sub _ _).trans (by
      linarith [T.start_bound ω b i l, T.start_bound w b i l])
  · exact fun l => (T.start_change R hR ω b i l).trans
      (mul_le_mul_of_nonneg_right hk (by positivity))
  · exact fun l k => (T.defect_bound ω b i l k).trans hk
  · exact fun l k => (T.defect_bound w b i l k).trans hk
  · exact fun l k => (abs_sub _ _).trans (by
      linarith [T.defect_bound ω b i l k, T.defect_bound w b i l k])
  · exact fun l k => (T.defect_change R hR ω b i l k).trans
      (mul_le_mul_of_nonneg_right hk (by positivity))

end BeyondBox.RankAssembly.Packet
