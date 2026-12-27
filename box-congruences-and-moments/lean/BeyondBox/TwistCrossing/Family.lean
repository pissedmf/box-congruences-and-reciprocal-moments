module

public import BeyondBox.TwistCrossing.Block
public import BeyondBox.CrossScale.Main
public import BeyondBox.CrossOutput.Main

/-!
# Choosing uniform constants and assembling the dyadic family
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.TwistCrossing

open BeyondBox.CrossBase BeyondBox.TwistAsymptotic

open BeyondBox.CrossOutput

variable {A B : ℤ} {P : ℕ} {n : ℕ} {α₁ α₂ d : ℝ}

/-- A common positive share for the lower bound on the triples, the
single-row main term and the passage from cX to X. -/
private theorem share {c : ℝ} (hp : 0 < P) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    ∃ μ : ℝ, 0 < μ ∧ μ * (64 * (P : ℝ)^2) ≤ 1 ∧ μ^2 ≤ c ∧ 2 * μ * 5 ^ n ≤ d := by
  let μ := min (1 / (64 * (P : ℝ)^2)) (min (Real.sqrt c) (d / (2 * 5 ^ n)))
  have hμ : 0 < μ := by unfold μ; positivity
  have h₁ : μ ≤ 1 / (64 * (P : ℝ)^2) := min_le_left _ _
  have h₂ : μ ≤ Real.sqrt c := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : μ ≤ d / (2 * 5 ^ n) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨μ, hμ, (le_div_iff₀ (by positivity)).mp h₁,
    (pow_le_pow_left₀ hμ.le h₂ 2).trans_eq (Real.sq_sqrt hc.le), ?_⟩
  rw [mul_comm 2, mul_assoc]
  exact (le_div_iff₀ (by positivity)).mp h₃

theorem assemble (ha : 1 / 8 ≤ α₁) (hab : α₁ < α₂) (hb : α₂ ≤ 0.1252)
    (hp : 0 < P) (hd : 0 < d)
    (he : ∀ᶠ t : ℝ in atTop, ∀ s : Scale, s.t = t → Tests A B (K A B) P s d n) :
    CrossingData A B α₁ α₂ n := by
  obtain ⟨μ, hμ, hcost, hsmall, hshare⟩ := share hp (c_pos A B) hd n
  obtain ⟨a, b, ha', hab', hb', hsc⟩ := CrossScale.scales ha hab hb (c_pos A B)
  have h₄ : ∀ᶠ t : ℝ in atTop, 24 ≤ μ ^ 2 * t ^ 4 :=
    ((tendsto_pow_atTop (α := ℝ) (by decide : 4 ≠ 0)).const_mul_atTop
      (pow_pos hμ 2)).eventually_ge_atTop _
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (he.and ((eventually_ge_atTop (4 * (64 * (P : ℝ)^2))).and h₄))
  refine ⟨Triple, Row, Unit, GroupIndex, a, b, μ, δ A B, K A B,
    ha', hab', hb', hμ, δ_pos A B, one_le_K A B, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hsc T] with X hx hlog hscale
  have hrec (i : ↥(transitionPairs a b X)) :
      ∃ (L : ConcreteBlock X μ n) (f : Entry → Candidate A B),
        (∀ y ∈ L.productive, (f y).Fits (δ A B) (K A B) X i.val) ∧
          Set.InjOn f L.productive := by
    obtain ⟨s, hst, hH, hJ, hR, hlogR⟩ := hscale i.val i.property
    obtain ⟨tests, start, large⟩ := hT s.t hst
    have h : Bounds s P X μ (c A B) d n :=
      ⟨hx, hlog, hlogR, hμ, hcost, hsmall, hshare, start, large, hR⟩
    obtain ⟨L, hl⟩ := block (one_le_K A B) hp h (tests s rfl)
    exact ⟨L, CrossOutput.output hH hJ hR (productive_nonempty h L) hl⟩
  choose L f hf using hrec
  exact ⟨⟨L, f, fun i => (hf i).1, fun i => (hf i).2⟩⟩

end BeyondBox.TwistCrossing
