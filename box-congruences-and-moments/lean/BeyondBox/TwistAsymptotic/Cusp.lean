module

public import BeyondBox.TwistAsymptotic.Tube
public import BeyondBox.TwistAsymptotic.Smooth
public import Mathlib.Tactic.Choose
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Uniform control near real branch directions
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace BeyondBox.TwistAsymptotic

def realG (A B : ℤ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 3 + A * p.1 * p.2 ^ 2 + B * p.2 ^ 3

def realQ (A B : ℤ) (p : ℝ × ℝ) : ℝ := p.2 * realG A B p

theorem realQ_continuous (A B : ℤ) : Continuous (realQ A B) := by
  unfold realQ realG
  fun_prop

theorem realQ_scale (A B : ℤ) (s : ℝ) (p : ℝ × ℝ) :
    realQ A B (s • p) = s ^ 4 * realQ A B p := by
  simp [realQ, realG]
  ring

namespace Cusp

/-- The missing slope denotes the denominator line. -/
def lin : Option ℝ → ℝ × ℝ → ℝ
  | none, p => p.2
  | some r, p => p.1 - r * p.2

theorem lin_scale (r : Option ℝ) (s : ℝ) (z : ℝ × ℝ) : lin r (s • z) = s * lin r z := by
  cases r
  · rfl
  · simp [lin]
    ring

variable {A B : ℤ} {p : ℝ × ℝ}

/-- At every nonzero vector a real linear divisor can be removed
leaving a continuous cofactor nonzero at the vector. -/
theorem local_divisor (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hp : p ≠ 0) :
    ∃ (r : Option ℝ) (g : ℝ × ℝ → ℝ), Continuous g ∧ g p ≠ 0 ∧
      ∀ z, realQ A B z = lin r z * g z := by
  by_cases hc : realG A B p = 0
  · have hy : p.2 ≠ 0 := by
      intro he
      have hx : p.1 = 0 := by simpa [realG, he] using hc
      exact hp (Prod.ext hx he)
    let r := p.1 / p.2
    have he : p.1 = r * p.2 := (div_mul_cancel₀ _ hy).symm
    have hr : r ^ 3 + (A : ℝ) * r + B = 0 := by
      unfold realG at hc
      rw [he] at hc
      apply mul_right_cancel₀ (pow_ne_zero 3 hy)
      linear_combination hc
    have hd : 3 * r ^ 2 + (A : ℝ) ≠ 0 := by
      intro hd
      have hs : 4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 ≠ 0 := by exact_mod_cast h
      have hb := binary_smooth hs (x := r) (y := 1)
        (by simpa using hd) (by linear_combination 4 * hr - r * hd)
      exact one_ne_zero hb.2
    let g := fun z : ℝ × ℝ => z.2 * (z.1 ^ 2 + r * z.1 * z.2 + (r ^ 2 + A) * z.2 ^ 2)
    refine ⟨some r, g, by unfold g; fun_prop, ?_, ?_⟩
    · have hgp : g p = (3 * r ^ 2 + A) * p.2 ^ 3 := by unfold g; rw [he]; ring
      rw [hgp]
      exact mul_ne_zero hd (pow_ne_zero _ hy)
    · intro z
      simp only [realQ, realG, lin, g]
      linear_combination z.2 ^ 4 * hr
  · exact ⟨none, realG A B, by unfold realG; fun_prop, hc, fun _ => rfl⟩

theorem local_bound (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hp : p ≠ 0) :
    ∃ (r : Option ℝ) (C : ℝ) (U : Set (ℝ × ℝ)), 0 < C ∧ IsOpen U ∧ p ∈ U ∧
      ∀ z ∈ U, |lin r z| ≤ C * |realQ A B z| := by
  obtain ⟨r, g, hg, hp', he⟩ := local_divisor h hp
  have hc := half_pos (abs_pos.mpr hp')
  refine ⟨r, (|g p| / 2)⁻¹, {z | |g p| / 2 < |g z|}, inv_pos.mpr hc,
    isOpen_lt continuous_const hg.abs, half_lt_self (abs_pos.mpr hp'), ?_⟩
  intro z hz
  rw [he, abs_mul, le_inv_mul_iff₀ hc, mul_comm]
  exact mul_le_mul_of_nonneg_left (le_of_lt hz) (abs_nonneg _)

/-- A finite list suffices simultaneously on the full unit sphere. -/
theorem cover (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ F : Finset (Option ℝ × ℝ), (∀ b ∈ F, 0 < b.2) ∧
      ∀ z : ℝ × ℝ, ‖z‖ = 1 → ∃ b ∈ F, |lin b.1 z| ≤ b.2 * |realQ A B z| := by
  let S := Metric.sphere (0 : ℝ × ℝ) 1
  have hn (x : S) : x.val ≠ 0 := by
    have hx := x.property
    intro he
    simp [S, he] at hx
  choose r C U hU using fun x : S => local_bound h (hn x)
  have hc : IsCompact S := isCompact_sphere _ _
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U (fun i => (hU i).2.1)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, (hU ⟨x, hx⟩).2.2.1⟩)
  refine ⟨t.image (fun i => (r i, C i)), ?_, ?_⟩
  · intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact (hU i).1
  · intro z hz
    have hzs : z ∈ S := by simpa [S] using hz
    obtain ⟨i, hi, hu⟩ := mem_iUnion₂.mp (ht hzs)
    exact ⟨_, Finset.mem_image_of_mem _ hi, (hU i).2.2.2 z hu⟩

end Cusp

end BeyondBox.TwistAsymptotic
