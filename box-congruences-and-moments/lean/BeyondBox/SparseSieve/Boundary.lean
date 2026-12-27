module

public import BeyondBox.SparseSieve.MainTerm

/-!
# The exact-cutoff boundary cost vanishes relative to the main term
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real Filter MultiplierMoment

variable {L x y α s : ℝ} {q : ℕ} {j : ℤ} {r b : ℚ} {v : Point}

theorem edge_nonneg (L : ℝ) (q : ℕ) : 0 ≤ edgeWidth L q := by
  have hp := mag_pos L 22
  unfold edgeWidth
  positivity

/-- The single zero residue is included in the error. -/
theorem edge_cost (h : Shape L x y q) :
    reserve L * ((width L x:ℝ)*width L y/q + 1) * (4 * edgeWidth L q + 4) ≤
      512/reserve L*mag L 18 + 32*reserve L*mag L 0.1 := by
  let V := (width L x:ℝ)*width L y
  have hq : 0 < (q:ℝ) := (mag_pos _ _).trans_le h.qlo
  have ht := reserve_pos L
  have hp := mag_pos L 22
  have hv : 1 ≤ V/q := (one_le_div hq).mpr (by unfold V; exact_mod_cast h.product)
  calc
    _ ≤ reserve L * (2*(V/q)) * (4 * edgeWidth L q + 4) := by
      have he := edge_nonneg L q
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by unfold V at *; linarith) ht.le) (by positivity)
    _ = 128/reserve L*(V/mag L 22) + 8*reserve L*(V/q) := by
      rw [edgeWidth]
      field_simp
      ring
    _ ≤ 128/reserve L*(4*mag L 40/mag L 22) + 8*reserve L*(4*mag L 0.1) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right h.volume_upper hp.le) (by positivity))
        (mul_le_mul_of_nonneg_left h.aspect (by positivity))
    _ = _ := by
      rw [show mag L 18 = mag L 40 / mag L 22 by rw [mag_div]; norm_num]
      ring

theorem edge_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {x y : ℝ} {q : ℕ}, Shape L x y q →
      reserve L * ((width L x:ℝ)*width L y/q + 1) * (4 * edgeWidth L q + 4) ≤
        ε*mag L 18 := by
  filter_upwards [reserve_grows.eventually (eventually_ge_atTop (512/(ε/2))),
    reserve_subpower (by norm_num : (0:ℝ)<0.02),
    scaled_absorb 32 (by positivity : 0 < ε/2) (show (0.12:ℝ)<18 by norm_num)]
    with L h₁ h₂ h₃
  intro x y q hs
  have hl : 512/reserve L ≤ ε/2 := (div_le_iff₀ (reserve_pos L)).mpr
    ((div_le_iff₀' (by positivity : 0 < ε/2)).mp h₁)
  have hr : 32*reserve L*mag L 0.1 ≤ ε/2*mag L 18 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 32)) (mag_pos _ _).le) ?_
    rw [mul_assoc,mag_mul,show (0.02:ℝ)+0.1=0.12 by norm_num]
    exact h₃
  exact (edge_cost hs).trans (by linarith [mul_le_mul_of_nonneg_right hl (mag_pos L 18).le])

theorem Shape.cost_mono (h : Shape L x y q) {T : ℝ} (ht : Cost ⌊mag L 60⌋₊ T) :
    Cost (width L x * width L y) T := by
  apply ht.mono
  apply Nat.le_floor
  rw [Nat.cast_mul]
  refine le_trans (mul_le_mul (h.left.trans h.roomy) (h.right.trans h.roomy)
    (by positivity) (mag_pos _ _).le) ?_
  rw [mag_mul]
  exact mag_mono h.pos.le (by norm_num)

theorem unit_multiplier (hj : j ∈ multipliers) (hq : 0 < q)
    (hr : rough (mag L 7.48) q) (hL : 2 < mag L 7.48) :
    IsCoprime j (q:ℤ) := by
  have h₂ : IsCoprime (2:ℤ) (q:ℤ) := by
    have h : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun he => hL.not_ge (by simpa using hr 2 (Nat.prime_two.mem_primeFactors he hq.ne')))
    exact_mod_cast h.isCoprime
  have h₄ : IsCoprime (4:ℤ) (q:ℤ) := by
    simpa using h₂.mul_left h₂
  simp only [multipliers,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  · exact isCoprime_one_left
  · exact h₂
  · exact h₄
  · exact isCoprime_one_left.neg_left
  · exact h₂.neg_left
  · exact h₄.neg_left

theorem boundary_transfer (hb : Basis α L r b)
    (h : Shape L x y (form r.den b.den v)) (hj : j ∈ multipliers)
    (ha : IsCoprime (j * numer r.num b.num v) (form r.den b.den v:ℤ))
    (ht : Cost ⌊mag L 60⌋₊ (reserve L)) (hs : 0 < s) (hl : threshold L s < 1) :
    |boxCount (j * α) (threshold L s) (mag L 20) x y -
      F (form r.den b.den v) (j * numer r.num b.num v) (initial (width L x))
        (initial (width L y)) (initial (cutoff L s (form r.den b.den v)))| ≤
      reserve L * ((width L x:ℝ)*width L y/form r.den b.den v + 1) *
        (4 * edgeWidth L (form r.den b.den v) + 4) := by
  refine unchanged_cutoff (zero_lt_one.trans h.qgt) ha
    (div_nonneg hs.le (mag_pos _ _).le) hl (edge_nonneg _ _) (h.cost_mono ht) ?_
  intro u _ hu w _ hw
  have he := hb.phase_change v (multiplier_bound hj)
    ((Nat.cast_le.mpr hu).trans h.left) ((Nat.cast_le.mpr hw).trans h.right)
  simpa only [Int.cast_mul,Int.cast_natCast] using he

end BeyondBox.SparseSieve
