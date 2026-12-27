module

public import BeyondBox.HyperCompletion.Base
public import BoxMoments.Pairing.Orient

/-!
# Uniform subpower losses up to the lifted modulus
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Pairs.Size BeyondBox.Pairs.Targets
open scoped Classical

namespace BeyondBox.HyperCompletion

variable {L M : ℕ → ℝ}

theorem Subpower.pos (h : Subpower L) {q : ℕ} (hq : 1 ≤ q) : 0 < L q :=
  zero_lt_one.trans_le (h.1 _ hq)

theorem Subpower.const {c : ℝ} (hc : 1 ≤ c) : Subpower (fun _ => c) := by
  refine ⟨fun _ _ => hc, fun ε hε => ⟨c, by linarith, fun q hq => ?_⟩⟩
  exact le_mul_of_one_le_right (zero_le_one.trans hc)
    (Real.one_le_rpow (Nat.one_le_cast.mpr hq) hε.le)

theorem Subpower.add (h : Subpower L) (k : Subpower M) : Subpower (fun q => L q + M q) := by
  refine ⟨fun q hq => (h.1 _ hq).trans (le_add_of_nonneg_right (k.pos hq).le), ?_⟩
  intro ε hε
  obtain ⟨A, ha, ha'⟩ := h.2 ε hε
  obtain ⟨B, hb, hb'⟩ := k.2 ε hε
  refine ⟨A + B, by positivity, fun q hq => ?_⟩
  rw [add_mul]
  exact add_le_add (ha' q hq) (hb' q hq)

theorem Subpower.mul (h : Subpower L) (k : Subpower M) : Subpower (fun q => L q * M q) := by
  refine ⟨fun q hq => one_le_mul_of_one_le_of_one_le (h.1 _ hq) (k.1 _ hq), ?_⟩
  intro ε hε
  obtain ⟨A, ha, ha'⟩ := h.2 _ (half_pos hε)
  obtain ⟨B, hb, hb'⟩ := k.2 _ (half_pos hε)
  refine ⟨A*B, by positivity, fun q hq => ?_⟩
  refine (mul_le_mul (ha' _ hq) (hb' _ hq) (k.pos hq).le (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add (show 0 < (q:ℝ) by exact_mod_cast hq), add_halves]

theorem Subpower.pow (h : Subpower L) (n : ℕ) : Subpower (fun q => L q ^ n) := by
  induction n with
  | zero => simpa using (Subpower.const (c := 1) le_rfl)
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem subpower_tau : Subpower (fun q => (q.divisors.card : ℝ)) := by
  refine ⟨fun q hq => Nat.one_le_cast.mpr (card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr
    (Nat.ne_of_gt hq)⟩), fun ε hε => ?_⟩
  obtain ⟨D, hD, hd⟩ := BoxMoments.Pairing.divisor_subpower hε
  exact ⟨D, zero_lt_one.trans_le hD, hd⟩

theorem subpower_log : Subpower (fun q => 1 + Real.log (q : ℝ)) := by
  refine ⟨fun q hq => le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr hq)),
    fun ε hε => ⟨1 + 1/ε, by positivity, fun q hq => ?_⟩⟩
  rw [add_mul, one_mul, one_div, inv_mul_eq_div]
  exact add_le_add (Real.one_le_rpow (Nat.one_le_cast.mpr hq) hε.le)
    (Real.log_le_rpow_div (Nat.cast_nonneg q) hε)

/-- Maximal loss encountered at any positive modulus up to q squared. -/
def envelope (L : ℕ → ℝ) (q : ℕ) : ℝ :=
  if h : 1 ≤ q then (Icc 1 (q^2)).sup'
    ⟨1, mem_Icc.mpr ⟨le_rfl, one_le_pow₀ h⟩⟩ L else 1

theorem le_envelope {m q : ℕ} (L : ℕ → ℝ) (hm : 1 ≤ m) (hmq : m ≤ q^2) :
    L m ≤ envelope L q := by
  have hq : 1 ≤ q := by
    by_contra! h
    have : q = 0 := by omega
    simp [this] at hmq
    omega
  rw [envelope, dite_eq_left hq]
  exact le_sup' L (mem_Icc.mpr ⟨hm, hmq⟩)

theorem Subpower.envelope (h : Subpower L) : Subpower (HyperCompletion.envelope L) := by
  refine ⟨fun q hq => (h.1 1 le_rfl).trans (le_envelope L le_rfl (one_le_pow₀ hq)), ?_⟩
  intro ε hε
  obtain ⟨D, hD, hd⟩ := h.2 _ (half_pos hε)
  refine ⟨D, hD, fun q hq => ?_⟩
  rw [HyperCompletion.envelope, dite_eq_left hq]
  refine sup'_le _ _ fun n hn => ?_
  obtain ⟨hl, hu⟩ := mem_Icc.mp hn
  refine (hd n hl).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
  have hm := Real.rpow_le_rpow (Nat.cast_nonneg (α := ℝ) n)
    (Nat.cast_le.mpr hu) (half_pos hε).le
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg q)] at hm
  norm_num at hm
  rwa [show 2 * (ε/2) = ε by ring] at hm

end BeyondBox.HyperCompletion
