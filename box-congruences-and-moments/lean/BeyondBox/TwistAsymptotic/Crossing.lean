module

public import BeyondBox.TwistAsymptotic.Band
public import BeyondBox.TwistAsymptotic.Block
public import BeyondBox.TwistAsymptotic.OnePoint

/-!
# New twists above the determinant transition
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- One census per dyadic pair. Output is required to be injective
within a single block only. Global separation is proved below. -/
structure Family (T Ω ι κ : Type*) (A B : ℤ) (I : Finset DyadicIndex)
    (X μ δ K : ℝ) (n : ℕ) where
  blocks : (i : I) → Block T Ω ι κ X μ n
  output : (i : I) → (Σ _z : T, Ω) → Candidate A B
  fits : ∀ i : I, ∀ v ∈ (blocks i).productive, (output i v).Fits δ K X i.val
  single : ∀ i : I, Set.InjOn (output i) ((blocks i).productive : Set (Σ _z : T, Ω))

namespace Family

variable {T Ω ι κ : Type*} {A B : ℤ} {I : Finset DyadicIndex} {X μ δ K : ℝ} {n : ℕ}
  (s : Family T Ω ι κ A B I X μ δ K n)

def records : Finset (Σ _i : I, Σ _z : T, Ω) :=
  I.attach.sigma fun i => (s.blocks i).productive

def direction (p : Σ _i : I, Σ _z : T, Ω) : Σ _d : ℕ, ℚ :=
  ⟨(s.output p.1 p.2).d, (s.output p.1 p.2).x⟩

theorem global_inj (hk : 1 ≤ K) :
    Set.InjOn s.direction (s.records : Set (Σ _i : I, Σ _z : T, Ω)) := by
  rintro ⟨i, v⟩ hv ⟨j, u⟩ hu he
  have hvi := (mem_sigma.mp hv).2
  have huj := (mem_sigma.mp hu).2
  have hx : (s.output i v).x = (s.output j u).x :=
    congrArg (fun p : Σ _d : ℕ, ℚ => p.2) he
  have hc := Candidate.x_injective hx
  have h₁ := s.fits i v hvi
  have h₂ := s.fits j u huj
  rw [hc] at h₁
  have hij : i = j := Subtype.ext (h₁.unique h₂ hk)
  subst j
  have hvu := s.single i hvi huj hc
  change v = u at hvu
  rw [hvu]

theorem mass (hx : 0 < X) (hμ : 0 < μ) (hl : 1 ≤ Real.log X) :
    (I.card : ℝ) * (μ ^ 3 / 4 * mainScale n X) ≤ (s.records.card : ℝ) := by
  rw [records, card_sigma, Nat.cast_sum]
  calc
    _ = ∑ _i ∈ I.attach, μ ^ 3 / 4 * mainScale n X := by rw [sum_const, card_attach, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun i _ => (s.blocks i).mass hx hμ hl

end Family

/-- The remaining arithmetic inputs include the pre-sieve estimates
in each block and the primitive-vector counts in its late-loss input. -/
def CrossingData (A B : ℤ) (α₁ α₂ : ℝ) (n : ℕ) : Prop :=
  ∃ (T Ω ι κ : Type) (a b μ δ K : ℝ), 1 / 4 + 2 * α₁ < a ∧ a < b ∧ b < 1 / 4 + 2 * α₂ ∧
    0 < μ ∧ 0 < δ ∧ 1 ≤ K ∧
    ∀ᶠ X in atTop, Nonempty (Family T Ω ι κ A B (transitionPairs a b X) X μ δ K n)

variable {A B : ℤ} {height : ℕ → ℚ → ℝ} {C α₁ α₂ : ℝ} {n : ℕ}

theorem crossing_directions (g : HeightData A B height C) (gu : HeightUpper A B height C)
    (ha : 0 < α₁) (hab : α₁ < α₂) (hc : CrossingData A B α₁ α₂ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in atTop,
      c * mainScale (n + 2) X ≤
        directionCount A B height C α₂ X - directionCount A B height C α₁ X := by
  obtain ⟨T, Ω, ι, κ, a, b, μ, δ, K, hl, hm, hu, hμ, hδ, hk, hf⟩ := hc
  have hap : 0 < a := by linarith
  obtain ⟨u, hup, he⟩ := many_pairs hap hm
  have hs := Candidate.between hk hδ ha hab hl hu (hap.trans hm) g gu
  refine ⟨u * μ ^ 3 / 4, by positivity, ?_⟩
  filter_upwards [hf, he, hs, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hb he' hs' hx hlog
  obtain ⟨s⟩ := hb
  have hsub : s.records.image s.direction ⊆ newDirections (positiveTwists X)
      (pointRows A B height C α₁ X) (pointRows A B height C α₂ X) := by
    intro p hp
    obtain ⟨⟨i, v⟩, hv, rfl⟩ := mem_image.mp hp
    exact hs' i.val i.property _ (s.fits i v (mem_sigma.mp hv).2)
  have hin := card_le_card hsub
  rw [card_image_of_injOn (s.global_inj hk)] at hin
  have hd : ∀ d ∈ positiveTwists X,
      pointRows A B height C α₁ X d ⊆ pointRows A B height C α₂ X d :=
    fun _ h => pointRows_mono g h hab.le
  have hpos := mainScale_pos n hx
  rw [directionCount, directionCount, ← newDirections_card hd]
  calc
    _ = u * Real.log X ^ 2 * (μ ^ 3 / 4 * mainScale n X) := by
      unfold mainScale
      rw [pow_add]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right he' (by positivity :
       0 ≤ μ ^ 3 / 4 * mainScale n X)).trans
      ((s.mass (one_pos.trans hx) hμ hlog).trans (by exact_mod_cast hin))

theorem crossing_twists (g : HeightData A B height C) (gu : HeightUpper A B height C)
    {R : Finset ℚ} (hR : RootSet A B R)
    (ha : 1 / 8 ≤ α₁) (hab : α₁ < α₂) (hb : α₂ ≤ 0.1252)
    (hc : CrossingData A B α₁ α₂ n)
    (hm : MultiplicityData positiveTwists (pointRows A B height C) (R.card + 1) (1 / 8 + α₂)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in atTop,
      c * mainScale (n + 2) X ≤ newTwists (positiveTwists X)
        (pointRows A B height C α₁ X) (pointRows A B height C α₂ X) := by
  obtain ⟨c, hc', he⟩ := crossing_directions g gu (by linarith) hab hc
  exact gain_transfer ha hab hb hR
    (Eventually.of_forall fun _ _ hd => pointRows_eligible g hR hd)
    (Eventually.of_forall fun _ _ hd => pointRows_mono g hd hab.le) hm hc' he

end BeyondBox.TwistAsymptotic
