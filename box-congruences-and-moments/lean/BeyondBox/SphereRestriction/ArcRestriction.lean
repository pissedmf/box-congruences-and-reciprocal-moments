module

public import BeyondBox.SphereRestriction.Arcs

/-!
# Restriction for a compact arclength curve on the torus
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open MeasureTheory SphereBands

variable {γ : ℝ → UnitAddTorus (Fin 3)} {a b T ε : ℝ}

private lemma shifted_lift {y : ℝ → Fin 3 → ℝ} (hy : ∀ j, ContDiff ℝ 2 (fun s => y s j))
    (hf : ∀ s ∈ Set.Icc a b, Fits γ y s) :
    (∀ j, ContDiff ℝ 2 (fun s => y (s+a) j)) ∧
    ∀ s ∈ Set.Icc (0:ℝ) (b-a), ∑ j, (deriv (fun t => y (t+a) j) s)^2 = 1 := by
  refine ⟨fun j => (hy j).comp (contDiff_id.add contDiff_const), ?_⟩
  intro s hs
  have hd (j : Fin 3) : deriv (fun t => y (t+a) j) s = deriv (fun t => y t j) (s+a) := by
    have h := ((hy j).differentiable (by decide) (s+a)).hasDerivAt.comp s
      ((hasDerivAt_id' s).add_const a)
    simpa using! h.deriv
  simp_rw [hd]
  exact (hf (s+a) ⟨by linarith [hs.1], by linarith [hs.2]⟩).2

private def mass (γ : ℝ → UnitAddTorus (Fin 3)) (A : Finset (Fin 3 → ℤ))
    (c : (Fin 3 → ℤ) → ℂ) (s : ℝ) : ℝ := ‖toral A c (γ s)‖^2

private lemma lifted_mass {y : ℝ → Fin 3 → ℝ} (hy : ∀ j, ContDiff ℝ 2 (fun s => y s j))
    (hf : ∀ s ∈ Set.Icc a b, Fits γ y s) (hab : a ≤ b)
    (A : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) :
    IntervalIntegrable (mass γ A c) volume a b ∧
    (∫ s in a..b, mass γ A c s) = ∫ s in (0:ℝ)..b-a, ‖toral A c (wrap (y (s+a)))‖^2 := by
  let f (s : ℝ) := ‖toral A c (wrap (y s))‖^2
  have hc : Continuous f := by
    have hcy (j) := (hy j).continuous
    unfold f
    simp_rw [toral_wrap]
    unfold eigen pair
    fun_prop
  have he : Set.EqOn (mass γ A c) f (Set.Icc a b) := by
    intro s hs
    exact congrArg (fun x => ‖toral A c x‖^2) (hf s hs).1
  refine ⟨ContinuousOn.intervalIntegrable_of_Icc hab (hc.continuousOn.congr he), ?_⟩
  have h := intervalIntegral.integral_comp_add_right (a := 0) (b := b-a) f a
  rw [zero_add, sub_add_cancel] at h
  exact (intervalIntegral.integral_congr (f := mass γ A c) (g := f) (by rw [Set.uIcc_of_le hab]; exact he)).trans h.symm

private lemma piece_bound (hb : OneBand 3) (he : 0 < ε) (hab : a ≤ b)
    {y : ℝ → Fin 3 → ℝ} (hy : ∀ j, ContDiff ℝ 2 (fun s => y s j))
    (hf : ∀ s ∈ Set.Icc a b, Fits γ y s) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (R : ℝ) (A : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ),
      2 ≤ R → (∀ n ∈ A, ∑ j, (n j : ℝ)^2 = R^2) →
      IntervalIntegrable (mass γ A c) volume a b ∧
      (∫ s in a..b, mass γ A c s) ≤ D * (R ^ ((1:ℝ)/4 + ε) * haarNorm (toral A c)) ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab'
  · exact ⟨0, le_rfl, fun _ _ _ _ _ => ⟨IntervalIntegrable.refl, by simp⟩⟩
  obtain ⟨h1, h2⟩ := shifted_lift hy hf
  obtain ⟨C, _, hC⟩ := torus_curve hb he (sub_pos.mpr hab') (fun s => y (s+a)) h1 h2
  refine ⟨C^2, sq_nonneg _, ?_⟩
  intro R A c hR hA
  obtain ⟨hi, heq⟩ := lifted_mass hy hf hab A c
  refine ⟨hi, ?_⟩
  rw [heq, ← mul_pow, ← mul_assoc]
  exact (Real.sqrt_le_iff.mp (hC R A c hR hA)).2

/-- The smooth-curve restriction estimate for a torus-valued curve with
local C² arclength coordinates. The proof does not require a global lift. -/
theorem torus_arc (hb : OneBand 3) (he : 0 < ε) (hT : 0 ≤ T)
    (hg : ArclengthArc γ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (A : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ),
      2 ≤ R → (∀ n ∈ A, ∑ j, (n j : ℝ)^2 = R^2) →
      Real.sqrt (∫ s in (0:ℝ)..T, ‖toral A c (γ s)‖ ^ 2) ≤
        C * R ^ ((1:ℝ)/4 + ε) * haarNorm (toral A c) := by
  obtain ⟨a, N, ha, hN, hm, hf⟩ := hg.partition hT
  choose y hy hfit using hf
  choose D hd hD using fun i => piece_bound hb he (hm (Nat.le_succ i)) (hy i) (hfit i)
  let B := 1 + ∑ i ∈ range N, D i
  have hsum : 0 ≤ ∑ i ∈ range N, D i := sum_nonneg fun _ _ => hd _
  have hB : 0 < B := by unfold B; positivity
  refine ⟨Real.sqrt B, by positivity, ?_⟩
  intro R A c hR hA
  have hr : 0 < R := by linarith
  have hn : 0 ≤ haarNorm (toral A c) := norm_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N)
    (f := mass γ A c) (μ := volume) (fun i _ => (hD i R A c hR hA).1)
  rw [ha, hN] at hs
  change (∫ s in (0:ℝ)..T, mass γ A c s) ≤ _
  rw [← hs, mul_assoc, mul_pow, Real.sq_sqrt hB.le]
  calc
    _ ≤ ∑ i ∈ range N, D i * (R ^ ((1:ℝ)/4 + ε) * haarNorm (toral A c)) ^ 2 :=
      sum_le_sum fun i _ => (hD i R A c hR hA).2
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (show ∑ i ∈ range N, D i ≤ B by unfold B; linarith)
        (sq_nonneg _)

end BeyondBox.SphereRestriction
