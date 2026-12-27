module

public import BeyondBox.MultiplierMoment.Grid
public import BeyondBox.MultiplierMoment.Bias
public import BeyondBox.MultiplierMoment.Variance

/-!
# Finite exceptional-set bounds on the balanced scale
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open BeyondBox.Pairs.Targets Filter Real

variable {q M N K H B : ℕ} {T U τ : ℝ}

theorem bias_absorbed (hq : 0 < q) (hn : 0 < N) (_ht : 0 ≤ T) (hh : 0 < τ)
    (hM : 8 * T * τ ≤ M) (hN : 8 * T * τ ≤ N) (hK : 8 * T * τ ≤ K) :
    T * ((M : ℝ) * N + ((M : ℝ) + N + 1) * K) / q ≤ D q M N K / (2 * τ) := by
  have h1 := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ (M : ℝ) * N)
  have h2 := mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ (N : ℝ) * K)
  have h3 := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ (M : ℝ) * K)
  have h4 := mul_le_mul_of_nonneg_right (hM.trans (le_mul_of_one_le_right
    (Nat.cast_nonneg M) (by exact_mod_cast hn : (1 : ℝ) ≤ N))) (Nat.cast_nonneg K)
  unfold D
  field_simp
  linarith

theorem grid_count [NeZero q] (hT : Cost B T) (hqB : q ≤ B) (hB : q * q * K < B)
    (hh : 0 < H) (h : (H : ℝ) + 1 ≤ U) (h1 : 8 * T ^ 5 ≤ U) (h2 : 512 * T ^ 20 ≤ U)
    (hM : U ^ 2 ≤ M) (hN : U ^ 2 ≤ N) (hK : U ^ 2 ≤ K)
    (ht : 56 * D q M N K / H ≤ τ) :
    ((exceptions q M N K τ).card : ℝ) * D q M N K ^ 2 ≤
      4 * U ^ 6 * q * (D q M N K + (K : ℝ) ^ 2) := by
  have hq := NeZero.pos q
  have htp := hT.pos
  have hD : 0 ≤ D q M N K := by unfold D; positivity
  have hU : 1 ≤ U := by linarith [Nat.cast_nonneg (α := ℝ) H]
  have h0 := zero_lt_one.trans_le hU
  have h3 : (H : ℝ) ≤ U := by linarith
  have h4 := h3.trans (le_self_pow₀ hU (by decide : (2 : ℕ) ≠ 0))
  have hm := Nat.cast_le.mp (h4.trans hM)
  have hn := Nat.cast_le.mp (h4.trans hN)
  have hk := Nat.cast_le.mp (h4.trans hK)
  have h5 : 8 * T ^ 5 * (H : ℝ) ≤ U ^ 2 := (mul_le_mul h1 h3 (by positivity) h0.le).trans_eq (sq U).symm
  let G := grid M N K H
  let R := (q : ℝ) * U * (D q M N K + (K : ℝ) ^ 2)
  have hs (x : ℕ × ℕ × ℕ) (hx : x ∈ G) : x.1 ≤ M ∧ x.2.1 ≤ N ∧ x.2.2 ≤ K := by
    simp only [G, grid, mem_product] at hx
    exact ⟨mesh_inside hx.1, mesh_inside hx.2.1, mesh_inside hx.2.2⟩
  have hl (u v : ℕ) (hu : u ≤ v) : initial u ⊆ initial v := by
    intro z hz
    obtain ⟨h', h''⟩ := mem_initial.mp hz
    exact mem_initial.mpr ⟨h', by omega⟩
  have hb (x) (hx : x ∈ G) :
      |mean q (initial x.1) (initial x.2.1) (initial x.2.2) - D q x.1 x.2.1 x.2.2| ≤
        D q M N K / (2 * H) := by
    obtain ⟨hx1, hx2, hx3⟩ := hs x hx
    have ha := bias_initial_windows (hT.mono hqB) (interval_initial x.1) (interval_initial x.2.1)
      (interval_initial x.2.2) ((card_initial _).le.trans hx1) ((card_initial _).le.trans hx2)
      (hl _ _ hx3)
    simp only [card_initial] at ha
    exact ha.trans (bias_absorbed hq (hh.trans_le hn) (by positivity) (by positivity)
      (h5.trans hM) (h5.trans hN) (h5.trans hK))
  have hv (x) (hx : x ∈ G) :
      (∑ a ∈ units q, value (fluctuation q a) (initial x.1) (initial x.2.1)
        (initial x.2.2)^2) ≤ R := by
    obtain ⟨hx1, hx2, hx3⟩ := hs x hx
    have ha : Admissible (initial x.1) (initial x.2.1) M N K :=
      ⟨interval_initial _, interval_initial _, (card_initial _).le.trans hx1,
        (card_initial _).le.trans hx2, .inl ⟨hl _ _ hx1, hl _ _ hx2⟩⟩
    simp only [value_fluctuation]
    exact (variance hT hqB hB ha (hl _ _ hx3)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.cast_le.mpr (Nat.totient_le q)) h2 (by positivity) (by positivity))
      (by positivity))
  have he := grid_exception hh hm hn hk ht hb hv
  have hg : (G.card : ℝ) ≤ U ^ 3 := by
    unfold G grid
    rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul, pow_succ, sq,
      mul_assoc U U U]
    have hi (u) : ((mesh u H).card : ℝ) ≤ U := by
      have := Nat.cast_le (α := ℝ) |>.mpr (mesh_card u H)
      rw [Nat.cast_add, Nat.cast_one] at this
      exact this.trans h
    gcongr <;> exact hi _
  have hh' : 0 < (H : ℝ) := by positivity
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at he
  have hp : 0 ≤ R := by unfold R; positivity
  refine he.trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hg hp)
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h3
      (by norm_num : (0 : ℝ) ≤ 2)) 2) (sq_nonneg _) (by positivity)).trans_eq ?_
  unfold R; ring

private theorem balance_numeric {V W q M N K n : ℝ}
    (hu : 1 ≤ U) (hw : 0 < W) (hq : 0 < q) (hm : 0 ≤ M) (hn : 0 ≤ N) (hk : 0 ≤ K)
    (hv : V ^ 2 * W = q * W ^ 2) (hp : 0 ≤ V)
    (h1 : V ≤ M * U) (h2 : V ≤ N * U) (h3 : W ≤ K * U) (h4 : K ≤ W * U)
    (h5 : n * (M * N * K / q) ^ 2 ≤ 4 * U ^ 6 * q * (M * N * K / q + K ^ 2)) :
    n ≤ 8 * U ^ 14 * q / W ^ 2 := by
  let D := M * N * K / q
  have hx := zero_lt_one.trans_le hu
  have hd : W ^ 2 ≤ D * U ^ 3 := by
    have hi := mul_le_mul (mul_le_mul h1 h2 hp (by positivity)) h3 hw.le (by positivity)
    rw [← sq, hv] at hi
    unfold D
    rw [div_mul_eq_mul_div, le_div_iff₀ hq, mul_comm (W ^ 2)]
    exact hi.trans_eq (by ring)
  have hd0 : 0 < D := pos_of_mul_pos_left ((by positivity : 0 < W ^ 2).trans_le hd) (by positivity)
  have ht : D + K ^ 2 ≤ 2 * D * U ^ 5 := by
    have ha := pow_le_pow_left₀ hk h4 2
    rw [mul_pow] at ha
    have hb := (ha.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg U)))
    have hc := le_mul_of_one_le_right hd0.le (one_le_pow₀ hu (n := 5))
    linarith
  have he := h5.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos hd0 2)
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right he (sq_nonneg W)) ?_)
  · exact le_of_eq (by ring)
  refine le_trans ?_ (le_of_eq (by ring :
    (4 * U ^ 6 * q * (2 * D * U ^ 5)) * (D * U ^ 3) = 8 * U ^ 14 * q * D ^ 2))
  exact mul_le_mul_of_nonneg_left hd (by positivity)

private theorem mesh_choice (hq : 1 < q) (ht : height q ≤ T) (hp : 1 ≤ T) :
    ∃ H : ℕ, 0 < H ∧ 56 * Real.log q ≤ H ∧ (H : ℝ) + 1 ≤ 16 * T := by
  have hx : (1 : ℝ) < q := by exact_mod_cast hq
  have hn := Real.log_pos hx
  have hu := Real.log_le_log (zero_lt_one.trans hx)
    (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
  refine ⟨⌈56 * Real.log q⌉₊, Nat.ceil_pos.mpr (by positivity), Nat.le_ceil _, ?_⟩
  unfold height at ht
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 56 * Real.log q)]

/-- The balanced exceptional exponent, uniform in a fixed neighbourhood of the stated
exponents. Only lower bounds for the long sides are needed in this version. -/
theorem balanced_exceptions {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q : ℕ in atTop, ∀ M N K : ℕ,
      (q : ℝ) ^ (20 / 31 - δ) ≤ M →
      (q : ℝ) ^ (20 / 31 - δ) ≤ N →
      (q : ℝ) ^ (9 / 31 - δ) ≤ K →
      (K : ℝ) ≤ (q : ℝ) ^ (9 / 31 + δ) →
      ((exceptions q M N K (D q M N K / Real.log q)).card : ℝ) ≤
        (q : ℝ) ^ ((13 : ℝ) / 31 + ε) := by
  let δ := min (1 / 100) (ε / 16)
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 / 100 := min_le_left _ _
  have hd2 : δ ≤ ε / 16 := min_le_right _ _
  refine ⟨δ, hd, ?_⟩
  filter_upwards [eventually_cost 4 20 1024 hd, eventually_gt_atTop 1] with q h hq
  obtain ⟨T, ht, hc⟩ := h
  have : NeZero q := ⟨by omega⟩
  have hp := ht.pos
  have hx : (1 : ℝ) < q := by exact_mod_cast hq
  have hqp := zero_lt_one.trans hx
  let U := (q : ℝ) ^ δ
  let V := (q : ℝ) ^ ((20 : ℝ) / 31)
  let W := (q : ℝ) ^ ((9 : ℝ) / 31)
  have hU : 1 ≤ U := Real.one_le_rpow hx.le hd.le
  have hu := zero_lt_one.trans_le hU
  have hw : 0 < W := by unfold W; positivity
  have hv : 0 < V := by unfold V; positivity
  have hB : q ≤ q ^ 4 := Nat.le_self_pow (by decide) _
  obtain ⟨H, hh, hτ, hH⟩ := mesh_choice hq (ht.harm _ hB) ht.one
  have h1 : (H : ℝ) + 1 ≤ U := hH.trans (by
    exact le_trans (by linarith [le_self_pow₀ ht.one (by decide : (20 : ℕ) ≠ 0)]) hc)
  have h2 : 8 * T ^ 5 ≤ U := by
    refine le_trans ?_ hc
    linarith [pow_le_pow_right₀ ht.one (by decide : (5 : ℕ) ≤ 20), pow_pos hp 5]
  have h3 : 512 * T ^ 20 ≤ U := by exact le_trans (by linarith [pow_pos hp 20]) hc
  intro M N K hl hr hk hk'
  rw [Real.rpow_sub hqp, div_le_iff₀ hu] at hl hr hk
  rw [Real.rpow_add hqp] at hk'
  have ha : U ^ 3 ≤ W := by
    unfold U W
    rw [← Real.rpow_mul_natCast hqp.le]
    apply Real.rpow_le_rpow_of_exponent_le hx.le
    norm_num; linarith
  have hb : U ^ 3 ≤ V := ha.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num))
  have hx' (m : ℕ) (h : U ^ 3 ≤ m * U) : U ^ 2 ≤ m := by
    rw [pow_succ] at h
    exact le_of_mul_le_mul_right h hu
  have hK : K ≤ q := by
    apply Nat.cast_le (α := ℝ) |>.mp
    refine hk'.trans ?_
    rw [← Real.rpow_add hqp]
    exact (Real.rpow_le_rpow_of_exponent_le hx.le
      (show (9 : ℝ) / 31 + δ ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
  have hq' : q * q * K < q ^ 4 := by
    refine (Nat.mul_le_mul_left (q * q) hK).trans_lt ?_
    rw [← sq, ← pow_succ]
    exact pow_lt_pow_right₀ hq (by decide)
  have htau : 56 * D q M N K / H ≤ D q M N K / Real.log q := by
    rw [div_le_div_iff₀ (by positivity) (Real.log_pos hx), mul_comm (56 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left hτ (by unfold D; positivity)
  have hxg := grid_count ht hB hq' hh h1 h2 h3 (hx' M (hb.trans hl))
    (hx' N (hb.trans hr)) (hx' K (ha.trans hk)) htau
  have hscale : V ^ 2 * W = (q : ℝ) * W ^ 2 := by
    unfold V W
    rw [← Real.rpow_mul_natCast hqp.le, ← Real.rpow_mul_natCast hqp.le,
      ← Real.rpow_add hqp, show (20 : ℝ) / 31 * (2 : ℕ) + 9 / 31 =
        1 + (9 : ℝ) / 31 * (2 : ℕ) by norm_num, Real.rpow_add hqp, Real.rpow_one]
  refine (balance_numeric hU hw hqp (Nat.cast_nonneg M) (Nat.cast_nonneg N)
    (Nat.cast_nonneg K) hscale hv.le hl hr hk hk' hxg).trans ?_
  have h8 : 8 ≤ U := by exact le_trans (by linarith [one_le_pow₀ ht.one (n := 20)]) hc
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ U ^ 14)) hqp.le)
    (sq_nonneg W)).trans ?_
  rw [← pow_succ' U 14]
  unfold U W
  rw [← Real.rpow_mul_natCast hqp.le, ← Real.rpow_mul_natCast hqp.le]
  have eq (x : ℝ) : (q : ℝ)^x * q = (q : ℝ)^(x+1) := by rw [Real.rpow_add hqp, Real.rpow_one]
  rw [eq, ← Real.rpow_sub hqp]
  apply Real.rpow_le_rpow_of_exponent_le hx.le
  norm_num
  linarith

end BeyondBox.MultiplierMoment
