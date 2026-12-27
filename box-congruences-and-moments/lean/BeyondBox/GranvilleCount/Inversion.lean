module

public import BeyondBox.GranvilleCount.Saving
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Möbius inversion at the true square part
-/

@[expose] public section

noncomputable section

open Finset ArithmeticFunction
open scoped Classical

namespace BeyondBox.GranvilleCount

open scoped ArithmeticFunction.Moebius

/-- The positive integers at most the real cutoff. -/
def below (L : ℝ) : Finset ℕ := Icc 1 ⌊L⌋₊

theorem mem_below {d : ℕ} {L : ℝ} : d ∈ below L ↔ 0 < d ∧ (d : ℝ) ≤ L := by
  rw [below, mem_Icc]
  exact ⟨fun h ↦ ⟨h.1, (Nat.le_floor_iff (by
    by_contra! hl
    rw [Nat.floor_of_nonpos hl.le] at h
    omega)).mp h.2⟩, fun h ↦ ⟨h.1, Nat.le_floor h.2⟩⟩

theorem below_card {L : ℝ} (hL : 0 ≤ L) : ((below L).card : ℝ) ≤ L := by
  simpa [below, Nat.card_Icc] using Nat.floor_le hL

theorem abs_mu (k : ℕ) : |(μ k : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]
  exact_mod_cast (abs_moebius_le_one (n := k))

theorem sum_mu (q : ℕ) :
    ∑ k ∈ q.divisors, (μ k : ℝ) = if q = 1 then 1 else 0 := by
  refine Eq.trans ?_ (ArithmeticFunction.one_apply (R := ℝ) (x := q))
  simpa only [coe_mul_zeta_apply, intCoe_apply] using
    congrArg (fun f : ArithmeticFunction ℝ ↦ f q) (coe_moebius_mul_coe_zeta (R := ℝ))

/-- A trial square part `d` passes `R` independently of the inversion index `k`.
The independence accommodates a congruence test at 2. -/
def ballot (q : ℕ) (R : ℕ → Prop) (d k : ℕ) : ℝ :=
  if R d ∧ d * k ∣ q then (μ k : ℝ) else 0

def weight (L : ℝ) (q : ℕ) (R : ℕ → Prop) : ℝ :=
  ∑ d ∈ below L, ∑ k ∈ below L, ballot q R d k

variable {L : ℝ} {q : ℕ} {R : ℕ → Prop}

theorem ballot_zero {d : ℕ} (hd : ¬ d ∣ q) (R : ℕ → Prop) (k : ℕ) :
    ballot q R d k = 0 :=
  ite_eq_right (fun h ↦ hd (dvd_trans (dvd_mul_right d k) h.2))

theorem ballot_sum (hq : 0 < q) (hL : (q : ℝ) ≤ L) {d : ℕ} (hd : 0 < d) :
    ∑ k ∈ below L, ballot q R d k = if d = q then (if R d then 1 else 0) else 0 := by
  by_cases h : d ∣ q
  · have hq' := Nat.div_pos (Nat.le_of_dvd hq h) hd
    have eq : (below L).filter (fun k ↦ d * k ∣ q) = (q/d).divisors := by
      ext k
      rw [mem_filter, Nat.mem_divisors, Nat.dvd_div_iff_mul_dvd h]
      refine ⟨fun ha ↦ ⟨ha.2, hq'.ne'⟩, fun ha ↦ ⟨?_, ha.1⟩⟩
      have hk := dvd_trans (dvd_mul_left k d) ha.1
      exact mem_below.mpr ⟨Nat.pos_of_dvd_of_pos hk hq, (Nat.cast_le.mpr
        (Nat.le_of_dvd hq hk)).trans hL⟩
    have e : q / d = 1 ↔ d = q := by
      constructor
      · intro he
        simpa only [he, mul_one] using Nat.mul_div_cancel' h
      · rintro rfl
        exact Nat.div_self hd
    by_cases t : R d
    · simp only [ballot, t, true_and, ← sum_filter, eq, sum_mu, e, ite_true]
    · simp [ballot, t]
  · have ne : d ≠ q := fun e ↦ h (e ▸ dvd_refl q)
    simp [ballot_zero h, ne]

theorem weight_exact (hq : 0 < q) (hL : (q : ℝ) ≤ L) :
    weight L q R = if R q then 1 else 0 := by
  calc
    _ = ∑ d ∈ below L, if d = q then (if R d then (1:ℝ) else 0) else 0 :=
      sum_congr rfl (fun _ hd ↦ ballot_sum hq hL (mem_below.mp hd).1)
    _ = _ := by rw [sum_ite_eq', ite_eq_left (mem_below.mpr ⟨hq, hL⟩)]

theorem abs_sum_divisors (hq : 0 < q) (f : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i, |f i| ≤ M) (hs : ∀ i, ¬ i ∣ q → f i = 0) :
    |∑ i ∈ below L, f i| ≤ q.divisors.card * M := by
  have e := sum_filter_of_ne (s := below L) (f := f) (p := fun i ↦ i ∣ q)
    (fun i _ hi ↦ of_not_not (fun hn ↦ hi (hs i hn)))
  rw [← e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ M (fun i _ ↦ hf i)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (fun i hi ↦
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hi).2, hq.ne'⟩))) hM

theorem weight_bound (hq : 0 < q) : |weight L q R| ≤ (q.divisors.card : ℝ)^2 := by
  rw [sq]
  apply abs_sum_divisors hq _ (by positivity)
  · intro d
    rw [← mul_one (q.divisors.card : ℝ)]
    apply abs_sum_divisors hq _ zero_le_one
    · intro k
      unfold ballot
      split
      · exact abs_mu k
      · simp
    · exact fun k hk ↦ ite_eq_right (fun h ↦ hk (dvd_trans (dvd_mul_left k d) h.2))
  · exact fun d hd ↦ sum_eq_zero (fun k _ ↦ ballot_zero hd R k)

end BeyondBox.GranvilleCount
