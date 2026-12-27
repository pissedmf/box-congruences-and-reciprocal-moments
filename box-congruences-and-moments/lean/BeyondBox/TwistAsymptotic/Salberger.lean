module

public import BeyondBox.TwistAsymptotic.Smooth
public import Mathlib.Data.Finset.Union

/-!
# Accounting for geometric lines in the Salberger estimate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistAsymptotic

abbrev ChartPoint := ℚ × ℚ × ℚ

/-- Rational points on any one geometric line satisfy this incidence
property whether or not the line descends to the ground field. -/
def InOneLine (A B u : ℚ) (L : Set ChartPoint) : Prop :=
  ∀ p ∈ L, ∀ q ∈ L, ∀ s t : ℚ,
    quartic A B (s * (p.2.2 * p.2.1) + t * (q.2.2 * q.2.1))
      (s * p.2.2 + t * q.2.2) = u ^ 2 * quartic A B (s * p.1 + t * q.1) (s + t)

theorem thin_on_line {A B u : ℚ} {H : ℝ} {L : Set ChartPoint} (hL : InOneLine A B u L)
    {T : Finset ChartPoint} (ht : ∀ p ∈ T, offSurface A B u H p) :
    (T.filter (· ∈ L)).card ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨x, y, z⟩ hp ⟨x', y', z'⟩ hq
  obtain ⟨hp', hpL⟩ := mem_filter.mp hp
  obtain ⟨_, hqL⟩ := mem_filter.mp hq
  have h := hL _ hpL _ hqL
  obtain ⟨hs, _, hn⟩ := ht _ hp'
  have hz : z ≠ 0 := by
    obtain ⟨_, b, _, d, hb, hd, _, _, he, _⟩ := hs
    change z = (d : ℚ) / b at he
    rw [he]
    exact div_ne_zero (by exact_mod_cast hd) (by exact_mod_cast hb)
  by_contra he
  apply hn
  refine ⟨z, x' - x, z' * y' - z * y, z' - z, hz, ?_, ?_⟩
  · by_contra! hbad
    obtain ⟨hx, hy, hz'⟩ := hbad
    have hzz := sub_eq_zero.mp hz'
    rw [hzz] at hy
    have hyy := mul_left_cancel₀ hz (sub_eq_zero.mp hy)
    exact he (by rw [sub_eq_zero.mp hx, hyy, hzz])
  · intro s t
    calc
      _ = quartic A B ((s - t) * (z * y) + t * (z' * y')) ((s - t) * z + t * z') := by
        congr 1 <;> ring
      _ = u ^ 2 * quartic A B ((s - t) * x + t * x') ((s - t) + t) := h (s - t) t
      _ = _ := by rw [sub_add_cancel]; congr 2; ring

/-- Published estimate, specialized to a smooth degree-four surface in
projective three-space. The discarded lines and the exceptional count
have constants uniform in the coefficients. -/
def UniformSurfaceBound : Prop :=
  ∃ C H₀ : ℝ, 0 < C ∧ ∀ (A B u : ℚ) (H : ℝ), u ≠ 0 → Smooth A B u → H₀ ≤ H →
    ∃ L : Finset (Set ChartPoint), (L.card : ℝ) ≤ C ∧ (∀ l ∈ L, InOneLine A B u l) ∧
      ∀ T : Finset ChartPoint, (∀ p ∈ T, smallProjective H p.1 p.2.1 p.2.2 ∧
        quartic A B (p.2.2 * p.2.1) p.2.2 = u ^ 2 * quartic A B p.1 1 ∧
        ∀ l ∈ L, p ∉ l) → (T.card : ℝ) ≤ C * H ^ (3 / 2 : ℝ) * Real.log H ^ 4

theorem salberger_of_uniform {A B : ℚ} (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (s : UniformSurfaceBound) : SalbergerBound A B := by
  obtain ⟨C, H₀, hc, hs⟩ := s
  refine ⟨C + C, max H₀ (Real.exp 1), by positivity, ?_⟩
  intro u H hu hh T ht
  obtain ⟨hh₀, hh₁⟩ := max_le_iff.mp hh
  obtain ⟨L, hL, hl, hg⟩ := hs A B u H hu (smooth_of_disc h hu) hh₀
  let U := L.biUnion fun l => T.filter (· ∈ l)
  have hU : U ⊆ T := by
    intro p hp
    obtain ⟨_, _, hp'⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hp').1
  have hcard : U.card ≤ L.card := by
    calc
      _ ≤ ∑ l ∈ L, (T.filter (· ∈ l)).card := card_biUnion_le
      _ ≤ ∑ _ ∈ L, 1 := sum_le_sum fun l hmem => thin_on_line (hl l hmem) ht
      _ = _ := by simp
  have hrest := hg (T \ U) (by
    intro p hp
    obtain ⟨hp', hn⟩ := mem_sdiff.mp hp
    exact ⟨(ht p hp').1, (ht p hp').2.1,
      fun l hmem hpl => hn (mem_biUnion.mpr ⟨l, hmem, mem_filter.mpr ⟨hp', hpl⟩⟩)⟩)
  have hH : 1 ≤ H := (Real.one_le_exp (by norm_num)).trans hh₁
  have hlog : 1 ≤ Real.log H := by simpa using Real.log_le_log (Real.exp_pos 1) hh₁
  have hcost : (U.card : ℝ) ≤ C * H ^ (3 / 2 : ℝ) * Real.log H ^ 4 := by
    have ht' := le_trans (by exact_mod_cast hcard : (U.card : ℝ) ≤ L.card) hL
    have hp := Real.one_le_rpow hH (by norm_num : (0 : ℝ) ≤ 3 / 2)
    exact ht'.trans ((le_mul_of_one_le_right hc.le hp).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog)))
  rw [← card_sdiff_add_card_eq_card hU, Nat.cast_add, add_mul, add_mul]
  exact add_le_add hrest hcost

end BeyondBox.TwistAsymptotic
