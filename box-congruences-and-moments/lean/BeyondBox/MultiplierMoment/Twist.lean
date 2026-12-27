module

public import BeyondBox.MultiplierMoment.MeshVariation
public import BeyondBox.MultiplierMoment.Progression

/-!
# Disjoint-interval variation from twisted initial sums
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment


open Filter

/-- External analytic input. On Dirichlet GRH the standard shifted
Perron estimate gives this for every polynomial twist height. -/
def TwistInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ∀ f : ℕ, 0 < f → f ≤ X → ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      ∀ W : ℕ, W ≤ X → ∀ t : ℝ, |t| ≤ (X : ℝ)^9 →
        ‖∑ n ∈ initial W, χ (n : ZMod f) * phase (t * Real.log n)‖ ^ 2 ≤
          (X : ℝ)^ε * W

variable {X W f : ℕ} {B : ℝ}

theorem twist_change (hx : 0 < X) (χ : DirichletCharacter ℂ f)
    (ht : ∀ t : ℝ, |t| ≤ (X : ℝ)^9 →
      ‖∑ n ∈ initial W, χ (n : ZMod f) * phase (t * Real.log n)‖ ≤ B)
    {m k : ℕ} (hm : m ∈ range (X^9)) (hk : k ∈ range (X^9)) :
    ‖∑ n ∈ initial W, χ (n : ZMod f) * phase (((m : ℝ) - k) * angle X n)‖ ≤ B := by
  let t := ((m : ℝ) - k) / (8 * X)
  let c := phase (((m : ℝ) - k) * (1 / 4))
  have h1 : |t| ≤ (X : ℝ)^9 := by
    have h' : (1 : ℝ) ≤ X := by exact_mod_cast hx
    have h2 : (m : ℝ) < (X : ℝ)^9 := by exact_mod_cast mem_range.mp hm
    have h3 : (k : ℝ) < (X : ℝ)^9 := by exact_mod_cast mem_range.mp hk
    unfold t
    rw [abs_div, abs_of_pos (by positivity : 0 < 8 * (X : ℝ))]
    exact (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 8 * (X : ℝ))).trans
      (abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) m], by linarith [Nat.cast_nonneg (α := ℝ) k]⟩)
  have he (n : ℤ) :
      χ (n : ZMod f) * phase (((m : ℝ) - k) * angle X n) =
        c * (χ (n : ZMod f) * phase (t * Real.log n)) := by
    rw [angle, mul_add, phase_add, show ((m : ℝ) - k) * (Real.log n / (8 * X)) =
      t * Real.log n by unfold t; ring]
    unfold c
    ring
  simp_rw [he]
  rw [← mul_sum, norm_mul, show ‖c‖ = 1 from phase_norm _, one_mul]
  exact ht _ h1

theorem spacing_cost (hx : 4 ≤ X) (hw : W ≤ X) :
    (W : ℝ) * (spacing X)⁻¹ ^ 2 ≤ ((X ^ 9 : ℕ) : ℝ) := by
  have hh : (4 : ℝ) ≤ X := by exact_mod_cast hx
  have hh' : (256 : ℝ) ≤ (X : ℝ)^4 := by
    have := pow_le_pow_left₀ (by norm_num) hh 4
    norm_num at this
    exact this
  rw [spacing, one_div, inv_inv, Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) (sq_nonneg _)).trans ?_
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hh'
    (by positivity : 0 ≤ (X : ℝ)^5)).trans_eq (by ring))

/-- Finite Fejer interpolation and shell-wise Plancherel turn the ordinary
twisted bound into the quadratic variation estimate. -/
theorem twist_variation (h : TwistInput) : UniformVariation := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 4,
    eventually_cost 9 2 2306 (by positivity : 0 < ε / 2),
    h (ε / 2) (by positivity)] with X hx hc ht
  obtain ⟨T, hT, hc⟩ := hc
  have hx' : 0 < X := by omega
  have hu : 0 < X^9 := by positivity
  have : NeZero (X ^ 9) := ⟨hu.ne'⟩
  have hp : 0 < (X : ℝ) := by positivity
  obtain ⟨H, hH, hH'⟩ := dyadic_height hT hu
  let v := (X : ℝ) ^ (ε / 2)
  have h1 : 1 ≤ v := Real.one_le_rpow (show (1 : ℝ) ≤ X by exact_mod_cast hx') (by positivity)
  have hv := zero_lt_one.trans_le h1
  have htp := hT.pos
  intro f hf hfx χ hχ W hw s A ha
  let B := Real.sqrt (v * W)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hB' : B ^ 2 = v * W := Real.sq_sqrt (by positivity)
  have ht' (t : ℝ) (h' : |t| ≤ (X : ℝ)^9) :
      ‖∑ n ∈ initial W, χ (n : ZMod f) * phase (t * Real.log n)‖ ≤ B :=
    le_of_sq_le_sq ((ht _ hf hfx χ hχ W hw t h').trans_eq hB'.symm) hB
  have h2 := mesh_variation (a := fun n => χ (n : ZMod f))
    (log_nodes hx' hw) ha hH (spacing_cost hx hw) hB
    (fun _ _ => χ.norm_le_one _) (fun _ hm _ hk => twist_change hx' χ ht' hm hk)
  refine h2.trans ?_
  rw [hB', show (X : ℝ)^ε = v * v by unfold v; rw [← Real.rpow_add hp, add_halves]]
  have h3 : ((H : ℝ) + 1)^2 ≤ (3 * T)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [hT.one]) 2
  have h4 : 1 ≤ T ^ 2 * v := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT.one) h1
  change 2306 * T ^ 2 ≤ v at hc
  linarith only [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ v * W),
    mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg W),
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ v * W)]

end BeyondBox.MultiplierMoment
