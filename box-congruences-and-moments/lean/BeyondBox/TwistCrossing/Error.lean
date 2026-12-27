module

public import BeyondBox.TwistCrossing.Projection

/-!
# Pair error on the first interval with a two-fifths exponent
-/

@[expose] public section

noncomputable section

open Filter Finset OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.TwistCrossing

open BeyondBox.TwistAsymptotic BeyondBox.TwistProjection

variable {A B : ℤ} {h : 4*A^3+27*B^2 ≠ 0}
  {c α X : ℝ} {U : ℝ → Finset ((ℕ × ℚ) × ℚ)}

/-- Project all independent pairs, keeping the finitely many small twists
in a separate constant. There is no power-law assumption on the pairs. -/
private theorem exceptional_rows (h : 4*A^3+27*B^2 ≠ 0) (hc : 0 < c)
    (hs : PairCases A B (canonicalHeight A B) (canonicalC A B) c (branchCount A B) U) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ᶠ X in atTop, ∃ E,
      LineRows (branchCount A B) c (floorCost A B (canonicalC A B)) (positiveTwists X) E
        (rescale (rows A B) c X) ∧
      directions E (rows A B (c - 1/8) X) ≤ Z + (U X).card := by
  obtain ⟨D₀, hh⟩ := hs
  let Y := max D₀ (Real.exp (floorThreshold c (floorCost A B (canonicalC A B))))
  let Z := directions (positiveTwists Y) (rows A B (c - 1/8) Y)
  have hz : 0 ≤ Z := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨Z, hz, ?_⟩
  filter_upwards [hh] with X hcase
  let paired := fun d : ℕ => ∀ x ∈ rows A B (c - 1/8) X d, ∃ y, ((d, x), y) ∈ U X
  let T := (positiveTwists X).filter fun d : ℕ => (d : ℝ) ≤ Y
  let E := (positiveTwists X).filter fun d : ℕ => (d : ℝ) ≤ Y ∨ paired d
  refine ⟨E, ⟨filter_subset _ _, fun _ hd _ hk => rescale_sub (height_data h) hc hd hk, ?_⟩,
    pair_cover_cost ⟨T, U X, ?_, ?_, le_rfl, ?_⟩⟩
  · intro d hd ho hne
    have hn : ¬ ((d : ℝ) ≤ Y ∨ paired d) := fun hd' => ho (mem_filter.mpr ⟨hd, hd'⟩)
    have hy : Y < d := lt_of_not_ge (fun h => hn (Or.inl h))
    obtain ⟨hl, hu⟩ := max_lt_iff.mp hy
    have hd1 : 1 ≤ d := (positiveTwists_mem.mp hd).1
    have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd1
    have hex := hcase d hd hl hne
    have hline := hex.resolve_right (fun hs => hn (Or.inr (by
      rw [rescale_one] at hs
      exact hs)))
    obtain ⟨x, hx, hh, hf⟩ := hline
    change x ∈ rescale (rows A B) c X 1 d at hx
    rw [rescale_one] at hx
    exact ⟨Real.log_nonneg hd', (Real.lt_log_iff_exp_lt (one_pos.trans_le hd')).mpr hu,
      canonicalHeight A B d x, hh, canonical_floor (height_data h) hd hx, hf⟩
  · intro d hd
    obtain ⟨hd, hy⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hd, Or.inl hy⟩
  · have hT : T ⊆ positiveTwists Y := by
      intro d hd
      obtain ⟨hd, hy⟩ := mem_filter.mp hd
      obtain ⟨hp, _, hs⟩ := positiveTwists_mem.mp hd
      exact positiveTwists_mem.mpr ⟨hp, hy, hs⟩
    exact sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => Nat.cast_nonneg _)
  · intro d hd ht
    obtain ⟨hd, h⟩ := mem_filter.mp hd
    exact h.resolve_left fun h' => ht (mem_filter.mpr ⟨hd, h'⟩)

theorem PairGeometry.cases (D : PairGeometry h) (hc : 0 < c) :
    PairCases A B (canonicalHeight A B) (canonicalC A B) c (branchCount A B)
      (charged h c) := by
  obtain ⟨D₀, hD⟩ := branch_threshold h
  refine ⟨D₀, Eventually.of_forall ?_⟩
  intro X d hd hlarge hs
  obtain ⟨hp, _, hf⟩ := positiveTwists_mem.mp hd
  obtain ⟨C, hq⟩ := D.group d hp hf
  exact C.dichotomy hd hc hq (hD d hf hlarge) hs

theorem PairGeometry.error (D : PairGeometry h) (v : TruncatedHeightInequality)
    (ha : 0 < α) (hb : α < 3 / 8) :
    ∃ C : ℝ, ∀ᶠ X in atTop, |countA A B α X - (branchCount A B : ℝ) * countN A B α X| ≤
      C * X ^ (2 / 5 : ℝ) := by
  have hc : 0 < 1 / 8 + α := by linarith
  obtain ⟨Z, hz, he⟩ := exceptional_rows h hc (D.cases hc)
  obtain ⟨C, hu⟩ := D.estimate v hc
  refine ⟨(1 + (branchCount A B : ℝ)) * (Z + C), ?_⟩
  filter_upwards [he, hu, eventually_ge_atTop (1 : ℝ)] with X he' hu' hx
  obtain ⟨E, hrows, hcost⟩ := he'
  have hl := first_interval (by linarith) (by linarith) hrows
  rw [rescale_one] at hl
  rw [show (1 / 8 : ℝ) + α - 1 / 8 = α by ring] at hl hcost
  refine hl.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul]
  exact hcost.trans (add_le_add
    (le_mul_of_one_le_right hz (Real.one_le_rpow hx (by norm_num))) hu')

end BeyondBox.TwistCrossing
