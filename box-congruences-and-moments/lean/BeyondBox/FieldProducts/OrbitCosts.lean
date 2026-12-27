module

public import BeyondBox.FieldProducts.Density

public import BeyondBox.FieldProducts.OrbitData

/-!
# Height and repetition costs for one varying orbit
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.FieldProducts.OrbitData


variable {n k : ℕ} {A E L Ω J : Type*}
    [Fintype Ω] [DecidableEq Ω] [Group J] [MulAction J Ω]
    (d : OrbitData n k A E L Ω J)

/-- The exponent left after subtracting the dimension of a root field. -/
def gain (n k : ℕ) : ℝ := (↑(k * n * (n - 1)) : ℝ) / 2

theorem gain_pos (hn : 2 ≤ n) (hk : 0 < k) : 0 < gain n k := by
  have hp : 0 < k * n * (n - 1) := Nat.mul_pos (Nat.mul_pos hk (by omega)) (by omega)
  unfold gain
  positivity

theorem weight_split (hn : 2 ≤ n) (k : ℕ) :
    k * (n : ℝ) * (n + 1) / 2 = (↑(k * n) : ℝ) + gain n k := by
  unfold gain
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  ring

def heightConst : ℝ :=
  d.fixedE * (d.fixedL * (2 * (n : ℝ)) ^ (k * n * (n - 1))) ^ (d.m / 2)

def repeatConst : ℝ := d.M * (4 * (n : ℝ) + 1) ^ (k * n)

theorem height_pos : 0 < d.heightConst := by
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) d.hn
  have hE := d.posE
  have hL := d.posL
  unfold heightConst
  positivity

theorem repeat_pos : 0 < d.repeatConst := by
  have hm := d.hM
  unfold repeatConst
  positivity

/-- Field discriminant at the weighted polynomial cutoff. -/
theorem height {T : ℝ} (hT : 0 < T) (ht : d.T₀ ≤ T)
    {x} (hx : x ∈ Fintype.piFinset (d.coeff T)) :
    d.disc (d.Eof x) ≤ d.heightConst * T ^ (d.m * gain n k) := by
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) d.hn
  have hf := d.full ht hx
  obtain ⟨_, _, _, hpos, _⟩ := d.tame x hf
  have hL := (d.tower x hf).trans (mul_le_mul_of_nonneg_left
    (diffProduct_bound hn hT (d.roots x) (d.box T ht x hx)) d.posL.le)
  have hh := (d.closure_disc x hf).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (le_trans (by positivity) hpos) hL (div_nonneg d.hm.le zero_le_two))
    d.posE.le)
  apply hh.trans
  have hp := d.posL
  unfold heightConst gain
  rw [mul_pow, ← mul_assoc d.fixedL, Real.mul_rpow (by positivity) (by positivity),
    ← rpow_natCast_mul hT.le, ← mul_assoc,
    show (↑(k * n * (n - 1)) : ℝ) * (d.m / 2) = d.m * (↑(k * n * (n - 1)) / 2) by ring]

/-- The root-counting loss is one factor of T for each archimedean
coordinate of the intermediate field. -/
theorem repeat_bound {T X : ℝ} (hT : 1 ≤ T) (ht : d.T₀ ≤ T)
    (hX : d.heightConst * T ^ (d.m * gain n k) ≤ X) :
    ((Fintype.piFinset (d.coeff T)).card : ℝ) ≤
      (d.repeatConst * T ^ (k * n)) * (d.fields X).card := by
  have hT' := lt_of_lt_of_le zero_lt_one hT
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) d.hn
  have hp := packing_bound (Fintype.piFinset (d.coeff T)) (d.fields X) d.Eof
    d.subfields d.Lof d.vec (R := (n : ℝ) * T) (by positivity)
    (fun x hx ↦ d.record x X (d.full ht hx) ((d.height hT' ht hx).trans hX))
    (fun x hx ↦ d.contains x (d.full ht hx)) d.bounded
    (fun x hx i ↦ by
      obtain ⟨j, a, ha⟩ := d.arch x (d.full ht hx) i
      exact ha.trans ((d.box T ht x hx j a).bound hn hT'))
    (fun _ hx _ hy ↦ d.separated (d.full ht hx) (d.full ht hy))
  apply hp.trans
  unfold repeatConst
  rw [mul_assoc (d.M : ℝ) ((4 * (n : ℝ) + 1) ^ (k * n)), ← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end BeyondBox.FieldProducts.OrbitData

namespace BeyondBox.FieldProducts.OrbitData


variable {n k : ℕ} {A E L Ω J : Type*}
    [Fintype Ω] [DecidableEq Ω] [Group J] [MulAction J Ω]
    (d : OrbitData n k A E L Ω J)

theorem sample_lower {T X : ℝ} (hT : 1 ≤ T) (ht : d.T₀ ≤ T)
    (hX : d.heightConst * T ^ (d.m * gain n k) ≤ X) :
    (d.C ^ n / d.repeatConst) * T ^ gain n k ≤ ((d.fields X).card : ℝ) := by
  have hT' := lt_of_lt_of_le zero_lt_one hT
  have hc := coefficient_count (k := k) (d.coeff T) hT' d.hC (d.lattice T ht)
  have hr := d.repeat_bound hT ht hX
  have hR := d.repeat_pos
  apply le_of_mul_le_mul_left _ (mul_pos hR (pow_pos hT' (k * n)))
  apply le_trans _ (hc.trans hr)
  rw [weight_split d.hn, rpow_add hT', rpow_natCast]
  exact le_of_eq (by field_simp)

/-- No specialization estimate or Diophantine conjecture enters the
denominator argument. Its inputs are listed in `OrbitData`. -/
theorem lower :
    FieldLower (fun X ↦ ((d.fields X).card : ℝ)) (1 / d.m) 0 := by
  have hD := d.height_pos
  have hM := d.repeat_pos
  have hC := d.hC
  have hm := d.hm
  have hq := gain_pos d.hn d.hk
  have hmq : 0 < d.m * gain n k := mul_pos hm hq
  let T := fun X : ℝ ↦ (X / d.heightConst) ^ (d.m * gain n k)⁻¹
  have ht : Tendsto T atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr hmq)).comp (tendsto_id.atTop_div_const hD)
  refine ⟨(d.C ^ n / d.repeatConst) / d.heightConst ^ (1 / d.m), by positivity, ?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop d.T₀),
    ht.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0] with X hT hT' hX
  have hbound : d.heightConst * T X ^ (d.m * gain n k) ≤ X := by
    unfold T
    rw [Real.rpow_inv_rpow (by positivity) hmq.ne']
    field_simp
    exact le_rfl
  apply le_trans _ (d.sample_lower hT' hT hbound)
  unfold T
  rw [pow_zero, mul_one, ← Real.rpow_mul (by positivity),
    show (d.m * gain n k)⁻¹ * gain n k = 1 / d.m by field_simp,
    Real.div_rpow hX.le hD.le]
  exact le_of_eq (by field_simp)

/-- The specialization upper estimate yields the stated power saving. -/
theorem specialization {g : ℝ} (hg : 2 ≤ g) {S : ℝ → ℝ}
    (upper : SpecializationUpper S (1 / (d.m + g - 1))) :
    Proportion S (fun X ↦ ((d.fields X).card : ℝ))
      (-(g - 1) / (d.m * (d.m + g - 1))) 0 :=
  wreath_proportion d.hm hg upper d.lower

end BeyondBox.FieldProducts.OrbitData
