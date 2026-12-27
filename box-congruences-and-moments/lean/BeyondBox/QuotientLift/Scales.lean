module

public import BeyondBox.FieldProducts.Dyadic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform degree-normalized scales and disjoint norm ranges
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open Filter Finset Real

/-- Number of ideal choices at the degree-normalized scale R = H^k. -/
def Abundance {A : Type*} (norm : A → ℕ) : Prop :=
  ∃ c l d : ℝ, 0 < c ∧ 0 < l ∧ 0 < d ∧ ∀ᶠ R : ℝ in atTop, ∃ S : Finset A,
    c * R ^ 5 ≤ (S.card : ℝ) ∧ ∀ x ∈ S, l * R ^ 9 ≤ (norm x : ℝ) ∧ (norm x : ℝ) ≤ d * R ^ 9

lemma abundance_of_degree {A : Type*} (norm : A → ℕ)
    {k : ℕ} (hk : 0 < k) {c l d : ℝ} (hc : 0 < c) (hl : 0 < l) (hd : 0 < d)
    (h : ∀ᶠ H : ℝ in atTop, ∃ S : Finset A, c * H ^ (5*k) ≤ (S.card : ℝ) ∧
      ∀ x ∈ S, l * H ^ (9*k) ≤ (norm x : ℝ) ∧ (norm x : ℝ) ≤ d * H ^ (9*k)) :
    Abundance norm := by
  refine ⟨c,l,d,hc,hl,hd,?_⟩
  have ht := tendsto_rpow_atTop (show 0 < (1 : ℝ)/k by positivity)
  filter_upwards [ht.eventually h, eventually_ge_atTop 0] with R hR h₀
  have he (n : ℕ) : (R ^ ((1 : ℝ)/k)) ^ (n*k) = R ^ n := by
    rw [Nat.mul_comm, pow_mul, ← rpow_mul_natCast h₀, div_mul_cancel₀ _ (by positivity),
      rpow_one]
  obtain ⟨S,hs,hx⟩ := hR
  simp only [he] at hs hx
  exact ⟨S,hs,hx⟩

variable {U : Type*} [Fintype U] [Nonempty U] {A : U → Type*}

lemma uniform_abundance (norm : ∀ u, A u → ℕ) (h : ∀ u, Abundance (norm u)) :
    ∃ c l d : ℝ, 0 < c ∧ 0 < l ∧ 0 < d ∧ ∀ᶠ R : ℝ in atTop, ∀ u, ∃ S : Finset (A u),
      c * R ^ 5 ≤ (S.card : ℝ) ∧
      ∀ x ∈ S, l * R ^ 9 ≤ (norm u x : ℝ) ∧ (norm u x : ℝ) ≤ d * R ^ 9 := by
  unfold Abundance at h
  choose c l d hc hl hd hs using h
  obtain ⟨i,_,hi⟩ := exists_min_image univ c univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_min_image univ l univ_nonempty
  obtain ⟨k,_,hk⟩ := exists_max_image univ d univ_nonempty
  refine ⟨c i,l j,d k,hc i,hl j,hd k,?_⟩
  filter_upwards [eventually_all.mpr hs, eventually_ge_atTop 0] with R hR h₀
  intro u
  obtain ⟨S, hS, hT⟩ := hR u
  exact ⟨S, (mul_le_mul_of_nonneg_right (hi u (mem_univ _)) (by positivity)).trans hS,
    fun x hx ↦ ⟨(mul_le_mul_of_nonneg_right (hj u (mem_univ _)) (by positivity)).trans
      (hT x hx).1, (hT x hx).2.trans (mul_le_mul_of_nonneg_right
      (hk u (mem_univ _)) (by positivity))⟩⟩

lemma separated_scales {B l d : ℝ} (hB : 1 < B) (hl : 0 < l) (hgap : d < l * B ^ 9)
    {a b : ℕ} (hab : a < b) : d * (B ^ a) ^ 9 < l * (B ^ b) ^ 9 := by
  have hB₀ : 0 < B := by linarith
  calc
    _ < l * B ^ 9 * (B ^ a) ^ 9 := mul_lt_mul_of_pos_right hgap (by positivity)
    _ = l * (B ^ (a+1)) ^ 9 := by rw [pow_succ B a, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ hB.le hab) _) hl.le

theorem choose_scales (norm : ∀ u, A u → ℕ) (h : ∀ u, Abundance (norm u)) :
    ∃ (B c d : ℝ) (a₀ : ℕ) (s : ∀ u, ℕ → Finset (A u)), 1 < B ∧ 0 < c ∧ 0 < d ∧
      (∀ u a, a₀ ≤ a → c * (B ^ a) ^ 5 ≤ ((s u a).card : ℝ)) ∧
      (∀ u a b, a₀ ≤ a → a₀ ≤ b → a ≠ b → Disjoint (s u a) (s u b)) ∧
      (∀ u a, a₀ ≤ a → ∀ x ∈ s u a, (norm u x : ℝ) ≤ d * (B ^ a) ^ 9) := by
  obtain ⟨c,l,d,hc,hl,hd,hs⟩ := uniform_abundance norm h
  let B := d / l + 1
  have hB : 1 < B := by unfold B; have := div_pos hd hl; linarith
  have hgap : d < l * B ^ 9 := by
    rw [mul_comm, ← div_lt_iff₀ hl]
    exact lt_of_lt_of_le (by unfold B; linarith : d/l < B)
      (by simpa using pow_le_pow_right₀ hB.le (by decide : 1 ≤ 9))
  obtain ⟨a₀,ha⟩ := eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt hB).eventually hs)
  let s : ∀ u, ℕ → Finset (A u) := fun u a ↦ if h : a₀ ≤ a then (ha a h u).choose else ∅
  have spec (u : U) (a : ℕ) (h : a₀ ≤ a) : c * (B ^ a) ^ 5 ≤ ((s u a).card : ℝ) ∧
      ∀ x ∈ s u a, l * (B ^ a) ^ 9 ≤ (norm u x : ℝ) ∧ (norm u x : ℝ) ≤ d * (B ^ a) ^ 9 := by
    unfold s
    rw [dite_eq_left h]
    exact (ha a h u).choose_spec
  refine ⟨B,c,d,a₀,s,hB,hc,hd,fun u a h ↦ (spec u a h).1,?_,
    fun u a h x hx ↦ ((spec u a h).2 x hx).2⟩
  intro u a b ha hb hab
  apply disjoint_left.mpr
  intro x hx hy
  have he := (spec u a ha).2 x hx
  have hf := (spec u b hb).2 x hy
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact (separated_scales hB hl hgap hlt).not_ge (hf.1.trans he.2)
  · exact (separated_scales hB hl hgap hgt).not_ge (he.1.trans hf.2)
end BeyondBox.QuotientLift
