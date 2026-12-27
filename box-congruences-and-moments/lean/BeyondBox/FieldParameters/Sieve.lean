module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import BeyondBox.Tail.Divisor

/-!
# A simultaneous signed sieve for the exact excess and the discriminant correction
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open ArithmeticFunction
open scoped Moebius

/-- The good part of the square-factor test. A non-squarefree second index
has zero coefficient, so the extra divisibility test need not inspect its powers. -/
def accepts (B K k d : ℕ) : Prop :=
  k ∣ K ∧ Nat.Coprime (B * k) (K / k) ∧ d ∣ K / k

/-- Positive test range. -/
def cuts (L : ℕ) : Finset ℕ := Icc 1 L

/-- A partial correction may depend on the exact-power index, but not on
the auxiliary square-divisor index. -/
def test (B K : ℕ) (A : ℕ → ℝ) (k d : ℕ) : ℝ :=
  if accepts B K k d then A k else 0

def signed (L : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ k ∈ cuts L, ∑ d ∈ cuts L, (μ d : ℝ) * f k d

theorem mobius_abs (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := d))

theorem mobius_sum {K L : ℕ} (hK : 0 < K) (hL : K ≤ L) :
    (∑ d ∈ cuts L, if d ∣ K then (μ d : ℝ) else 0) = if K = 1 then 1 else 0 := by
  have he : (cuts L).filter (· ∣ K) = K.divisors := by
    ext i
    rw [mem_filter, cuts, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨h.2, hK.ne'⟩, fun h ↦
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 hK, (Nat.le_of_dvd hK h.1).trans hL⟩, h.1⟩⟩
  rw [← sum_filter, he]
  have hs := congrArg (fun f : ArithmeticFunction ℝ ↦ f K) coe_moebius_mul_coe_zeta
  simpa only [coe_mul_zeta_apply, intCoe_apply, ArithmeticFunction.one_apply] using hs

theorem signed_exact {K L : ℕ} (B : ℕ) (hK : 0 < K) (hL : K ≤ L) (A : ℕ → ℝ) :
    signed L (test B K A) = A K := by
  unfold signed
  have reduce (k : ℕ) (hk : k ∈ cuts L) :
      (∑ d ∈ cuts L, (μ d : ℝ) * test B K A k d) = if k = K then A K else 0 := by
    by_cases h : k ∣ K ∧ Nat.Coprime (B * k) (K / k)
    · have hd := Nat.div_pos (Nat.le_of_dvd hK h.1) (mem_Icc.mp hk).1
      have hq : K / k = 1 ↔ k = K := by
        exact ⟨Nat.eq_of_dvd_of_div_eq_one h.1, fun e ↦ e.symm ▸ Nat.div_self hK⟩
      have hm (d : ℕ) : (μ d : ℝ) * test B K A k d =
          (if d ∣ K / k then (μ d : ℝ) else 0) * A k := by
        have ha : accepts B K k d ↔ d ∣ K / k :=
          ⟨fun e ↦ e.2.2, fun e ↦ ⟨h.1, h.2, e⟩⟩
        simp only [test, ha, mul_ite, ite_mul, mul_zero, zero_mul]
      simp_rw [hm]
      rw [← sum_mul, mobius_sum hd ((Nat.div_le_self K k).trans hL)]
      simp only [hq]
      split
      · rename_i e
        simp [e]
      · simp
    · have he : k ≠ K := by
        rintro rfl
        exact h (by simp [Nat.div_self hK])
      have hn (d : ℕ) : ¬ accepts B K k d := fun h' ↦ h ⟨h'.1, h'.2.1⟩
      simp [test, hn, he]
  rw [sum_congr rfl reduce, sum_ite_eq']
  simp only [show K ∈ cuts L from mem_Icc.mpr ⟨hK, hL⟩, ↓reduceIte]

theorem sum_abs_supported {s : Finset ℕ} {K : ℕ} (hK : 0 < K)
    {f : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hs : ∀ i ∈ s, f i ≠ 0 → i ∣ K)
    (hb : ∀ i ∈ s, |f i| ≤ M) :
    |∑ i ∈ s, f i| ≤ K.divisors.card * M := by
  let u := s.filter (fun i ↦ f i ≠ 0)
  have hu : u ⊆ K.divisors := fun i hi ↦ by
    obtain ⟨his, he⟩ := mem_filter.mp hi
    exact Nat.mem_divisors.mpr ⟨hs i his he, hK.ne'⟩
  have eq : ∑ i ∈ u, f i = ∑ i ∈ s, f i :=
    sum_subset (filter_subset _ _) fun i hi hiu ↦ by
      by_contra h
      exact hiu (mem_filter.mpr ⟨hi, h⟩)
  rw [← eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ u, M := sum_le_sum fun i hi ↦ hb i (mem_filter.mp hi).1
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hu)) hM

theorem signed_bound {K : ℕ} (B L : ℕ) (hK : 0 < K) {A : ℕ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ k, k ∣ K → |A k| ≤ M) :
    |signed L (test B K A)| ≤ (K.divisors.card : ℝ) ^ 2 * M := by
  rw [signed, sq, mul_assoc]
  refine sum_abs_supported hK (by positivity) ?_ ?_
  · intro k _ he
    by_contra h
    simp [test, accepts, h] at he
  · intro k _
    refine sum_abs_supported hK hM ?_ ?_
    · intro d _ he
      by_contra h
      have hn : ¬ accepts B K k d := fun e ↦ h (e.2.2.trans (Nat.div_dvd_of_dvd e.1))
      simp [test, hn] at he
    · intro d _
      unfold test
      split
      · rename_i h
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (mobius_abs _)).trans (hb k h.1)
      · simpa using hM

theorem divisor_square {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 0 < K → (K.divisors.card : ℝ) ^ 2 ≤ C * (K : ℝ) ^ ε := by
  refine ⟨Pairs.Tail.cost (ε / 2) ^ 2, sq_nonneg _, fun K hK ↦ ?_⟩
  have h := Pairs.Tail.pointwise hK (half_pos he) (by linarith)
  refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
  rw [mul_pow, ← Real.exp_natCast_mul, Real.rpow_def_of_pos (by positivity)]
  congr 2
  push_cast
  ring

end BeyondBox.FieldParameters
