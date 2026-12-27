module

public import BeyondBox.FieldProducts.TensorBounds
public import BeyondBox.FieldProducts.Density

/-!
# Density of direct-product specialization sets
-/

@[expose] public section

noncomputable section

open Filter Real Function
open scoped Classical

namespace BeyondBox.FieldProducts

variable {S N : ℝ → ℝ}

/-- A nontrivial abelian normal subgroup is the case covered by Alberts,
Corollary 1.7. The regular-action lower exponent is 1/a with a < m. -/
theorem direct_abelian {m g : ℝ} (hg : 2 ≤ g) (k : ℕ)
    (upper : SpecializationUpper S (1 / (m + g - 1)))
    (alberts : ∃ a : ℝ, 0 < a ∧ a < m ∧ FieldLower N (1 / a) 0) :
    Proportion S N 0 k ∧ ∃ η > (0 : ℝ), Proportion S N (-η) 0 := by
  obtain ⟨a, ha, ham, lower⟩ := alberts
  have h : 1 / (m + g - 1) < 1 / a := one_div_lt_one_div_of_lt ha (by linarith)
  have r := proportion_of_counts upper lower
  exact ⟨r.to_log (sub_neg.mpr h) k, _, sub_pos.mpr h, by rw [neg_sub]; exact r⟩

variable {J : Type*} [Fintype J] [Nonempty J] {A K : J → Type*}
  {E Γ G : Type*} [Group Γ] [Group G] [Finite G]
  {d : ProductData J A K E Γ G}

/-- Riemann--Hurwitz and the factor construction imply the logarithmic
density bound. Strict inequality in one coordinate gives a power saving. -/
theorem direct_product (t : TensorBounds d) {g : ℝ} (hg : 2 ≤ g)
    (hrh : ∀ i, t.δ i ≤ (g - 1) / t.m)
    (upper : SpecializationUpper S (1 / (t.m + g - 1))) :
    let N := fun X ↦ ((d.fields X).card : ℝ)
    Proportion S N 0 (Fintype.card J - 1) ∧
      ((∃ i, t.δ i < (g - 1) / t.m) → ∃ η > (0 : ℝ), Proportion S N (-η) 0) := by
  let Q := 2 * (t.m + g - 1)
  have hm := t.mpos
  have hQ : 0 < Q := by unfold Q; linarith
  have hq (i) : t.q i ≤ Q := by
    have h := (le_div_iff₀ hm).mp (hrh i)
    unfold TensorBounds.q Q
    linarith
  have he : 2 / Q = 1 / (t.m + g - 1) := by
    have h : 0 < t.m + g - 1 := by linarith
    unfold Q
    field_simp
  let N := fun X ↦ ((d.fields X).card : ℝ)
  have lower : FieldLower N (2 / Q) (Fintype.card J - 1) := t.lower hQ hq
  rw [he] at lower
  refine ⟨?_, ?_⟩
  · simpa only [sub_self] using proportion_of_counts upper lower
  · rintro ⟨i, hi⟩
    have hqi : t.q i < Q := by
      have h := (lt_div_iff₀ hm).mp hi
      unfold TensorBounds.q Q
      linarith
    have hl : FieldLower N (2 / t.q i) 0 := by
      simpa only [FieldLower, pow_zero, mul_one] using t.lower_one i
    have h : 1 / (t.m + g - 1) < 2 / t.q i := by
      rw [← he]
      exact div_lt_div_of_pos_left zero_lt_two (t.q_pos i) hqi
    refine ⟨_, sub_pos.mpr h, ?_⟩
    rw [neg_sub]
    exact proportion_of_counts upper hl

end BeyondBox.FieldProducts
