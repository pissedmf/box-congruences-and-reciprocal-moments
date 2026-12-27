module

public import BeyondBox.SquareAlgebra.Residues
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum

/-!
# A fixed product box giving five real roots
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Icosahedron Filter Topology

def FiveRoots (g : ℝ → ℝ) : Prop := ∃ s : Finset ℝ, s.card = 5 ∧ ∀ x ∈ s, g x = 0

def FiveReal (u v : ℝ) : Prop := FiveRoots (f u v)

/-- Alternating signs at six ordered arguments produce five distinct roots. -/
theorem five_of_signs {g : ℝ → ℝ} (hg : Continuous g)
    {a b c d e f : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f)
    (ha : g a < 0) (hb : 0 < g b) (hc : g c < 0) (hd : 0 < g d)
    (he : g e < 0) (hf : 0 < g f) : FiveRoots g := by
  obtain ⟨x, ⟨_, hxb⟩, hx⟩ := intermediate_value_Ioo hab.le hg.continuousOn ⟨ha, hb⟩
  obtain ⟨y, ⟨hby, hyc⟩, hy⟩ := intermediate_value_Ioo' hbc.le hg.continuousOn ⟨hc, hb⟩
  obtain ⟨z, ⟨hcz, hzd⟩, hz⟩ := intermediate_value_Ioo hcd.le hg.continuousOn ⟨hc, hd⟩
  obtain ⟨w, ⟨hdw, hwe⟩, hw⟩ := intermediate_value_Ioo' hde.le hg.continuousOn ⟨he, hd⟩
  obtain ⟨t, ⟨het, _⟩, ht⟩ := intermediate_value_Ioo hef.le hg.continuousOn ⟨he, hf⟩
  have hxy := hxb.trans hby
  have hyz := hyc.trans hcz
  have hzw := hzd.trans hdw
  have hwt := hwe.trans het
  have hxz := hxy.trans hyz
  have hxw := hxz.trans hzw
  have hyw := hyz.trans hzw
  refine ⟨{x,y,z,w,t}, ?_, ?_⟩
  · simp [hxy.ne, hyz.ne, hzw.ne, hwt.ne, hxz.ne, hxw.ne, hyw.ne,
      (hxw.trans hwt).ne, (hyw.trans hwt).ne, (hzw.trans hwt).ne]
  · intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem R_scale {H : ℝ} (hH : H ≠ 0) (d u v : ℤ) :
    ((R d u v : ℤ) : ℝ) = H ^ 9 * R ((d : ℝ) / H) ((u : ℝ) / H) ((v : ℝ) / H ^ 3) := by
  rw [cast_R, ← R_weight, mul_div_cancel₀ _ hH, mul_div_cancel₀ _ hH,
    mul_div_cancel₀ _ (pow_ne_zero _ hH)]

private abbrev BoxPoint := ℝ × ℝ × ℝ

private def centre : BoxPoint := (1, 0, 2)

private def value (x : ℝ) (t : BoxPoint) : ℝ := f (t.2.1 / t.1) (t.2.2 / t.1 ^ 3) x

private theorem value_cts (x : ℝ) : ContinuousAt (value x) centre := by
  unfold value f
  fun_prop (disch := norm_num [centre])

private theorem sign_box :
    ∀ᶠ t : BoxPoint in 𝓝 centre, FiveReal (t.2.1 / t.1) (t.2.2 / t.1 ^ 3) := by
  have h0 := (value_cts (-4)).tendsto.eventually (eventually_lt_nhds
    (show value (-4) centre < 0 by norm_num [value, centre, f]))
  have h1 := (value_cts (-2)).tendsto.eventually (eventually_gt_nhds
    (show 0 < value (-2) centre by norm_num [value, centre, f]))
  have h2 := (value_cts 0).tendsto.eventually (eventually_lt_nhds
    (show value 0 centre < 0 by norm_num [value, centre, f]))
  have h3 := (value_cts 1).tendsto.eventually (eventually_gt_nhds
    (show 0 < value 1 centre by norm_num [value, centre, f]))
  have h4 := (value_cts 2).tendsto.eventually (eventually_lt_nhds
    (show value 2 centre < 0 by norm_num [value, centre, f]))
  have h5 := (value_cts 3).tendsto.eventually (eventually_gt_nhds
    (show 0 < value 3 centre by norm_num [value, centre, f]))
  filter_upwards [h0, h1, h2, h3, h4, h5] with t ha hb hc hd he hf
  exact five_of_signs (g := f (t.2.1 / t.1) (t.2.2 / t.1 ^ 3)) (by unfold f; fun_prop)
    (a := -4) (b := -2) (c := 0) (d := 1) (e := 2) (f := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hb hc hd he hf

theorem good_box : ∃ ε : ℝ, 0 < ε ∧ ∀ d u v : ℝ,
    |d - 1| < ε → |u| < ε → |v - 2| < ε → 0 < d ∧
    7000 < -R d u v ∧ -R d u v < 7200 ∧ FiveReal (u / d) (v / d ^ 3) := by
  have hc : ContinuousAt (fun t : BoxPoint => -R t.1 t.2.1 t.2.2) centre := by
    unfold R
    fun_prop
  have hd : ContinuousAt (fun t : BoxPoint => t.1) centre := continuousAt_fst
  have h : ∀ᶠ t : BoxPoint in 𝓝 centre, 0 < t.1 ∧ 7000 < -R t.1 t.2.1 t.2.2 ∧
      -R t.1 t.2.1 t.2.2 < 7200 ∧ FiveReal (t.2.1 / t.1) (t.2.2 / t.1 ^ 3) := by
    refine (hd.tendsto.eventually (eventually_gt_nhds ?_)).and
      ((hc.tendsto.eventually (eventually_gt_nhds ?_)).and
      ((hc.tendsto.eventually (eventually_lt_nhds ?_)).and sign_box)) <;>
      norm_num [centre, R]
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε, hε, fun d u v hd hu hv => hε' (y := (d,u,v)) ?_⟩
  simpa [centre, Prod.dist_eq, Real.dist_eq, max_lt_iff] using And.intro hd (And.intro hu hv)

end BeyondBox.SquareAlgebra
