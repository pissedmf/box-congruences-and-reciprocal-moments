module

public import BeyondBox.MultiplierMoment.Assemble
public import BeyondBox.MultiplierMoment.Initial
public import BeyondBox.MultiplierMoment.Lifting

/-!
# Direct second moment for prescribed intervals
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open BeyondBox.Pairs.Hyperbola
open Filter

variable {I J L : Finset ℤ} {q M N K d j b B : ℕ} {T : ℝ}

structure Admissible (I J : Finset ℤ) (M N K : ℕ) : Prop where
  left : Interval I
  right : Interval J
  lsize : I.card ≤ M
  rsize : J.card ≤ N
  location : (I ⊆ initial M ∧ J ⊆ initial N) ∨ (K ≤ M ∧ K ≤ N)

theorem initial_admissible (M N K : ℕ) :
    Admissible (initial M) (initial N) M N K :=
  ⟨interval_initial _, interval_initial _, (card_initial M).le, (card_initial N).le,
    .inl ⟨Subset.refl _, Subset.refl _⟩⟩

theorem slice_length (hi : Interval I) (hs : I.card ≤ M)
    (h : I ⊆ initial M ∨ j ≤ M) (hj : 0 < j) (hb : 0 < b) :
    ((slice (j * b) I).card : ℝ) ≤ 2 * M / (j : ℝ) := by
  have h1 := Nat.mul_pos hj hb
  have h2 : (j : ℝ) ≤ (j * b : ℕ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_right j hb)
  have h3 : 0 < (j : ℝ) := by positivity
  have ht := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) M) h3 h2
  rw [mul_div_assoc]
  rcases h with hi' | h'
  · exact ((slice_le h1 hi').trans ht).trans (by
      linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) M) h3.le])
  have h4 := (abs_le.mp (slice_approx hi h1)).2
  have h5 := (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs)
    (Nat.cast_nonneg (α := ℝ) (j * b))).trans ht
  have h6 := (one_le_div h3).mpr (Nat.cast_le.mpr h')
  linarith

theorem scale {A C U : ℝ} (hq : 0 < q) (hd : d ∣ q)
    (hu : 0 ≤ U) (h1 : A * C * d ≤ 4 * (M : ℝ) * N) (h4 : U ≤ (K : ℝ)) :
    A * C * U + ((q / d : ℕ) : ℝ) * U ^ 2 ≤
      ((q / d : ℕ) : ℝ) * (4 * (D q M N K + (K : ℝ) ^ 2)) := by
  have hp := Nat.pos_of_dvd_of_pos hd hq
  have h5 : A * C * U ≤ ((q / d : ℕ) : ℝ) * (4 * D q M N K) := by
    rw [D, Nat.cast_div_charZero hd]
    have h6 := mul_le_mul h1 h4 hu (by positivity)
    have h7 : 0 < (d : ℝ) := by positivity
    calc
      _ ≤ 4 * (M : ℝ) * N * K / d := (le_div_iff₀ h7).mpr
        (by rw [mul_right_comm (A * C)]; exact h6)
      _ = _ := by field_simp
  rw [mul_add, mul_add]
  exact add_le_add h5 (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ hu h4 2).trans (by linarith [sq_nonneg (K : ℝ)])) (by positivity))

theorem slice_product (h : Admissible I J M N K) (hp : 0 < d) (hj : j ∣ d)
    (hb : 0 < b) (hk : d ≤ K) :
    ((slice (j * b) I).card : ℝ) * (slice (d / j) J).card * d ≤ 4 * (M : ℝ) * N := by
  have h1 := Nat.pos_of_dvd_of_pos hj hp
  have h2 := quotient_pos hp hj
  have h4 : ((slice (j * b) I).card : ℝ) ≤ 2 * M / (j : ℝ) := by
    apply slice_length h.left h.lsize _ h1 hb
    exact h.location.imp And.left fun hh => (Nat.le_of_dvd hp hj).trans (hk.trans hh.1)
  have h5 : ((slice (d / j) J).card : ℝ) ≤ 2 * N / ((d / j : ℕ) : ℝ) := by
    have hv : J ⊆ initial N ∨ d / j ≤ N :=
      h.location.imp And.right fun hh => (Nat.div_le_self d j).trans (hk.trans hh.2)
    simpa using slice_length h.right h.rsize hv h2 (show 0 < 1 by decide)
  have h6 := mul_le_mul ((le_div_iff₀ (by positivity : 0 < (j : ℝ))).mp h4)
    ((le_div_iff₀ (by positivity : 0 < ((d / j : ℕ) : ℝ))).mp h5) (by positivity) (by positivity)
  rw [mul_mul_mul_comm, ← Nat.cast_mul j (d / j), Nat.mul_div_cancel' hj] at h6
  exact h6.trans_eq (by ring)

private theorem level_bound [NeZero q] (hT : Cost B T) (hqB : q ≤ B) (hB : q * q * K < B)
    (h : Admissible I J M N K) (hL : L ⊆ initial K) (hd : d ∣ q) (hj : j ∣ d) (hb : 0 < b) :
    moment (q / d) (slice (j * b) I) (slice (d / j) J) (slice d L) ≤
      ((q / d).totient : ℝ) ^ 2 * (512 * T ^ 14 * (D q M N K + (K : ℝ) ^ 2)) := by
  have hq := NeZero.pos q
  have hp := Nat.pos_of_dvd_of_pos hd hq
  have hf := quotient_pos hq hd
  have : NeZero (q / d) := ⟨hf.ne'⟩
  have h1 := Nat.pos_of_dvd_of_pos hj hp
  have h2 := quotient_pos hp hj
  have ht := hT.pos
  have h0 : 0 ≤ D q M N K := by unfold D; positivity
  have h3 := slice_mono hp hL
  rw [slice_initial hp] at h3
  by_cases hk : K < d
  · rw [Nat.div_eq_of_lt hk] at h3
    have he : slice d L = ∅ := eq_empty_of_forall_notMem fun r hr => by
      have := mem_initial.mp (h3 hr); omega
    rw [he]
    have hz (f : ℕ) (A C : Finset ℤ) : moment f A C ∅ = 0 := by simp [moment, energy3, S]
    rw [hz]; positivity
  have hu : ((K / d : ℕ) : ℝ) ≤ K := Nat.cast_le.mpr (Nat.div_le_self K d)
  have h7 := scale hq hd (Nat.cast_nonneg (K / d)) (slice_product h hp hj hb (le_of_not_gt hk)) hu
  have h8 := (Nat.div_le_self q d).trans hqB
  have h9 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.div_le_self q d) (Nat.div_le_self q d))
    (Nat.div_le_self K d)
  refine (imprimitive hT h8 (h9.trans_lt hB) (h.left.pull (Nat.mul_pos h1 hb)) (h.right.pull h2)
    h3).trans ?_
  refine (mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 128 * T ^ 12 * ((q / d : ℕ) : ℝ))).trans ?_
  have hv := pow_le_pow_left₀ (Nat.cast_nonneg _) (totient_lower (hT.tau _ h8) hf) 2
  have hw := mul_le_mul_of_nonneg_right hv
    (by positivity : 0 ≤ 512 * T ^ 12 * (D q M N K + (K : ℝ) ^ 2))
  refine le_trans ?_ (hw.trans_eq (by ring))
  exact le_of_eq (by ring)

/-- A finite form of the unconditional variance estimate for both permitted positions. -/
theorem variance [NeZero q] (hT : Cost B T) (hqB : q ≤ B) (hB : q * q * K < B)
    (h : Admissible I J M N K) (hL : L ⊆ initial K) :
    (∑ a ∈ units q, ((F q a I J L : ℝ) - mean q I J L)^2) ≤
      (q.totient : ℝ) * (512 * T ^ 20) * (D q M N K + (K : ℝ)^2) := by
  have ht := hT.pos
  have h0 : 0 ≤ D q M N K := by unfold D; positivity
  have hh := from_levels (s := {()}) (hT.mono hqB) (fun _ => I) (fun _ => J) (fun _ => L)
    (by positivity : 0 ≤ 512 * T ^ 14 * (D q M N K + (K : ℝ)^2))
    (fun d hd j hj b hb => by
      rw [sum_singleton]
      exact level_bound hT hqB hB h hL (Nat.dvd_of_mem_divisors hd)
        (Nat.dvd_of_mem_divisors hj) (Nat.pos_of_mem_divisors hb))
  rw [sum_singleton] at hh
  exact hh.trans_eq (by ring)

theorem varBound : VarBound := by
  intro ε he
  filter_upwards [eventually_cost 4 20 512 he, eventually_ge_atTop 2] with X h hx
  obtain ⟨T, hT, ht⟩ := h
  intro q M N K hq hq' _ _ hk
  have : NeZero q := ⟨hq.ne'⟩
  have hB : q * q * K < X ^ 4 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul hq' hq') hk).trans_lt ?_
    rw [← sq, ← pow_succ]
    exact pow_lt_pow_right₀ hx (by decide)
  have hB' : q ≤ X ^ 4 := hq'.trans (Nat.le_self_pow (by decide : 4 ≠ 0) X)
  refine (variance hT hB' hB (initial_admissible M N K) (Subset.refl _)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
    (by unfold D; positivity)

end BeyondBox.MultiplierMoment
