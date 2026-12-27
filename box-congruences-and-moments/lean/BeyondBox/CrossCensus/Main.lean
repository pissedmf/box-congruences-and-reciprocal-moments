module

public import BeyondBox.CrossCensus.Total
public import BeyondBox.CrossSmall.Main

/-!
# Concrete regular census above the determinant transition
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossCensus

open BeyondBox.CrossBase BeyondBox.TwistAsymptotic

variable {A B : ℤ} {K : ℝ} {L P p : ℕ} {s : Scale} {z : Triple} {x : Row}

open Filter

private theorem retained_row {Ω : Type*} {t W C : ℝ} {x : Ω}
    (r : RegularCensus Ω Unit t W C) (h : () ∈ r.tests) (hx : x ∈ r.survives) :
    x ∈ r.candidates ∧ x ∉ r.rejects () := by
  obtain ⟨hc,he⟩ := mem_sdiff.mp hx
  exact ⟨hc,fun hb => he (mem_biUnion.mpr ⟨(),h,hb⟩)⟩

theorem Early.census (e : Early A B K P s z) (hPL : P = primorial L)
    (hd : 4*A^3 + 27*B^2 ≠ 0)
    (hL : (4*A^3 + 27*B^2).natAbs ≤ L) (hl : 100 ≤ L) :
    Census A B K P s z := by
  have hp : (1:ℝ) ≤ (P:ℝ) := by exact_mod_cast e.hp
  have hc : 5 ≤ 64 * (P:ℝ)^2 := by nlinarith
  have ht := one_pos.trans_le s.start
  have hw := width s
  let r : RegularCensus Row Unit s.t s.W (64 * (P:ℝ)^2) :=
    { candidates := base K s P z
      tests := {()}
      rejects := fun _ => rejected A B K s L P z
      T := main K s P z
      ratio := fun _ => 1/20
      err := fun _ => 5 * (s.W/s.t^9)
      nonneg := main_nonneg e.hk
      size := e.size
      initial := e.initial.trans (div_le_div_of_nonneg_right
        (le_mul_of_one_le_left hw.le (by linarith)) (by positivity))
      removal := fun _ _ => e.removal hPL hd hL hl
      density := by norm_num
      errors := by
        rw [sum_singleton,← mul_div_assoc]
        gcongr }
  refine ⟨r,rfl,?_⟩
  intro x hx
  obtain ⟨hh,he⟩ := retained_row r (mem_singleton_self _) hx
  exact regular hPL e.hz hh he

/-- For each sufficiently deep fixed prime cutoff, all sufficiently high
blocks admit the regular census simultaneously for every selected triple. -/
theorem census (dist : ∀ P : ℕ, 0 < P → CrossDistribution.Distribution K P)
    (hd : 4*A^3 + 27*B^2 ≠ 0) (hk : 1 ≤ K) :
    ∀ᶠ L : ℕ in atTop, ∀ᶠ t : ℝ in atTop, ∀ s : Scale, s.t = t → ∀ z : Triple,
      Good A B (primorial L) s z → Census A B K (primorial L) s z := by
  filter_upwards [eventually_ge_atTop (4*A^3 + 27*B^2).natAbs,
    eventually_ge_atTop 100] with L hL hl
  have hp := primorial_pos L
  filter_upwards [eventually_ge_atTop (10:ℝ), eventually_ge_atTop (4*K),
    eventually_ge_atTop (CrossSmall.threshold A B (primorial L)), dist _ hp]
      with t ht htk hts hdist
  intro s hs z hz
  subst t
  have e : Early A B K (primorial L) s z :=
    { hk := hk
      hp := hp
      hz := hz
      ht := ht
      tk := htk
      estimate := fun j θ r v n hr hv hvl hn hcp hcn he =>
        hdist s le_rfl j θ r v n hr hv hvl hn hcp hcn he _ (fun _ => mem_rows)
      excluded := CrossSmall.not_resonant hp hts hz }
  exact e.census rfl hd hL hl

end BeyondBox.CrossCensus
