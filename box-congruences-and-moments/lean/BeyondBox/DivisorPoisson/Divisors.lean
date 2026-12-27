module

public import BeyondBox.DivisorProfile.Bands
public import Mathlib.Data.Matrix.Mul
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Factoring centered divisor measures and contracting Fourier bands
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

/-! ## Acting by a bounded random translate on every frequency band -/

namespace BeyondBox.DivisorPoisson

open DivisorProfile MeasureTheory

/-- An operational support bound for a (finite) characteristic function. -/
structure Shift (S : ℝ) (F : ℝ → ℂ) : Prop where
  cont : Continuous F
  bounded : ∀ t, ‖F t‖ ≤ 1
  symm : ∀ t, F (-t) = starRingEnd ℂ (F t)
  move : ∀ (k : ℕ) (G : ℝ → ℂ) (x C : ℝ), Continuous G →
    (∀ y, |y| ≤ S → ‖band k G (x-y)‖ ≤ C) →
    ‖band k (fun t => F t * G t) x‖ ≤ C

theorem phase_neg (x : ℝ) : phase (-x) = starRingEnd ℂ (phase x) := by
  simp [phase, ← Complex.exp_conj, map_ofNat]

theorem shift_uniform {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (Y : ι → ℝ)
    {S : ℝ} (h : ∀ i ∈ s, |Y i| ≤ S) :
    Shift S (fun t => (s.card : ℂ)⁻¹ * ∑ i ∈ s, phase (-t * Y i)) where
  cont := by fun_prop
  bounded := by
    intro t
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)).trans ?_
    simp only [norm_phase, sum_const, nsmul_eq_mul, mul_one]
    exact (inv_mul_cancel₀ (by exact_mod_cast hs.card_pos.ne')).le
  symm := by
    intro t
    simp [map_sum, ← phase_neg]
  move := by
    intro k G x C hG hC
    have hi (i : ι) (_ : i ∈ s) :
        IntegrableOn (fun t => G t * phase (t * (x - Y i))) (bandSet k) :=
      ((show Continuous (fun t => G t * phase (t * (x - Y i))) by
          fun_prop).integrableOn_Icc).mono_set (bandSet_sub k)
    have he (t : ℝ) :
        ((s.card : ℂ)⁻¹ * ∑ i ∈ s, phase (-t * Y i)) * G t * phase (t*x) =
          (s.card : ℂ)⁻¹ * ∑ i ∈ s, G t * phase (t * (x - Y i)) := by
      simp only [mul_assoc, sum_mul]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [show t * (x-Y i) = -t * Y i + t*x by ring, phase_add]
      ring
    simp only [band, he, integral_const_mul, integral_finsetSum _ hi, norm_mul, norm_inv,
      Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi' => hC _ (h i hi')))
      (by positivity)).trans ?_
    rw [sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (by exact_mod_cast hs.card_pos.ne')]

theorem shift_one : Shift 0 (fun _ => 1) := by
  simpa [phase] using (shift_uniform {()} (singleton_nonempty ()) (fun _ => 0) (S := 0)
    (by simp))

namespace Shift

variable {A B : ℝ} {F G : ℝ → ℂ}

theorem mono (h : Shift A F) (hab : A ≤ B) : Shift B F :=
  { h with move := fun k H x C hc hm => h.move k H x C hc fun y hy => hm y (hy.trans hab) }

theorem mul (hF : Shift A F) (hG : Shift B G) :
    Shift (A+B) (fun t => F t * G t) where
  cont := hF.cont.mul hG.cont
  bounded := by
    intro t
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hF.bounded t)).trans (hG.bounded t)
  symm := by simp [hF.symm, hG.symm]
  move := by
    intro k H x C hc hm
    simp only [mul_assoc]
    refine hF.move k _ _ _ (hG.cont.mul hc) ?_
    intro y hy
    refine hG.move k H _ _ hc ?_
    intro z hz
    rw [sub_sub]
    exact hm _ ((abs_add_le y z).trans (add_le_add hy hz))

theorem prod {ι : Type*} (s : Finset ι) {S : ι → ℝ} {H : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, Shift (S i) (H i)) :
    Shift (∑ i ∈ s, S i) (fun t => ∏ i ∈ s, H i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using shift_one
  | @insert a s ha ih =>
    rw [sum_insert ha]
    simp only [prod_insert ha]
    exact (h _ (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem pow (h : Shift A F) (n : ℕ) : Shift (n * A) (fun t => F t ^ n) := by
  simpa [nsmul_eq_mul] using (prod (range n) (S := fun _ => A) (H := fun _ => F) fun _ _ => h)

theorem contract (h : Shift A F) (k : ℕ) (hG : Continuous G) :
    bandNorm k (fun t => F t * G t) ≤ bandNorm k G := by
  apply ciSup_le
  intro x
  exact h.move k G _ _ hG fun _ _ => norm_band_le_bandNorm k hG _

end Shift

end BeyondBox.DivisorPoisson

/-! ## Uniform digits and the product of their Fourier transforms -/

namespace BeyondBox.DivisorPoisson

open DivisorProfile

def digit (r : ℕ) (i : Fin (r+1)) : ℝ := (i.val : ℝ) - (r:ℝ) / 2

theorem abs_digit (r : ℕ) (i : Fin (r+1)) : |digit r i| ≤ r / 2 := by
  have hi : (i.val : ℝ) ≤ r := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  unfold digit
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.val], by linarith⟩

theorem digit_sep (r : ℕ) {i j : Fin (r+1)} (h : i ≠ j) :
    1 ≤ |digit r i - digit r j| := by
  unfold digit
  rw [sub_sub_sub_cancel_right]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hlt
  · rw [abs_sub_comm]
    exact (le_abs_self _).trans' (by
      have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
      linarith)
  · exact (le_abs_self _).trans' (by
      have : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hlt
      linarith)

def letter (r : ℕ) (y t : ℝ) : ℂ :=
  (↑(r+1 : ℕ) : ℂ)⁻¹ * ∑ i : Fin (r+1), phase (-t * (digit r i * y))

theorem shift_letter (r : ℕ) (y : ℝ) :
    Shift (r / 2 * |y|) (letter r y) := by
  unfold letter
  simpa only [card_univ, Fintype.card_fin] using
    (shift_uniform univ univ_nonempty (fun i => digit r i * y) (S := r / 2 * |y|) (by
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_digit r i) (abs_nonneg _)))

theorem letter_zero (r : ℕ) (t : ℝ) : letter r 0 t = 1 := by
  simp only [letter, mul_zero, phase, Complex.ofReal_zero, Complex.exp_zero, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fin, mul_one]
  exact inv_mul_cancel₀ (by positivity)

def column {m : ℕ} (r : ℕ) (v : Fin m → Fin (r+1)) : Fin m → ℝ := digit r ∘ v

def columns (m r : ℕ) : Finset (Fin m → ℝ) := univ.image (column (m := m) r)

theorem phase_sum {ι : Type*} (s : Finset ι) (Y : ι → ℝ) :
    phase (∑ i ∈ s, Y i) = ∏ i ∈ s, phase (Y i) := by
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | @insert a s ha ih => rw [sum_insert ha, phase_add, ih, prod_insert ha]

theorem prod_letter {m : ℕ} (r : ℕ) (y : ℝ) (ξ : Fin m → ℝ) :
    (∏ i, letter r y (ξ i)) =
      ((↑(r+1 : ℕ) : ℂ)⁻¹)^m *
      ∑ v : Fin m → Fin (r+1), phase (-(column r v ⬝ᵥ ξ) * y) := by
  simp only [letter, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    Fintype.prod_sum]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [← phase_sum, dotProduct, ← sum_neg_distrib, sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [column, Function.comp_apply]
  ring

end BeyondBox.DivisorPoisson

/-! ## Factoring the divisor Fourier transform into independent prime terms -/

namespace BeyondBox.DivisorPoisson

open DivisorProfile ArithmeticFunction

def additivePhase (u : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else phase (u * Real.log n), by simp⟩

theorem additivePhase_apply (u : ℝ) {n : ℕ} (hn : n ≠ 0) :
    additivePhase u n = phase (u * Real.log n) := by simp [additivePhase, hn]

theorem additivePhase_mult (u : ℝ) : (additivePhase u).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [additivePhase_apply u one_ne_zero, phase], ?_⟩
  intro m n hm hn _
  rw [additivePhase_apply u (mul_ne_zero hm hn), additivePhase_apply u hm,
    additivePhase_apply u hn, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast hm) (by exact_mod_cast hn), mul_add, phase_add]

def divisorPhase (u : ℝ) : ArithmeticFunction ℂ :=
  (zeta : ArithmeticFunction ℂ) * additivePhase u

theorem divisorPhase_mult (u : ℝ) : (divisorPhase u).IsMultiplicative :=
  (isMultiplicative_zeta.natCast).mul (additivePhase_mult u)

theorem divFT_separate (r : ℕ) (X : ℝ) (n : ℕ) (t : ℝ) :
    divFT r X n t = ((n^r).divisors.card : ℂ)⁻¹ *
      (divisorPhase (-t / Real.log X) (n^r) *
        phase (t / Real.log X * (r / 2 * Real.log n))) := by
  rw [divFT, divisorPhase, coe_zeta_mul_apply, sum_mul]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  rw [additivePhase_apply _ (Nat.pos_of_mem_divisors hd).ne', ← phase_add]
  congr 1
  unfold divPos
  ring

theorem divFT_mul (r : ℕ) (X : ℝ) {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (h : n.Coprime m) (t : ℝ) :
    divFT r X (n*m) t = divFT r X n t * divFT r X m t := by
  have h' : (n^r).Coprime (m^r) := (h.pow_left r).pow_right r
  simp only [divFT_separate, mul_pow, h'.card_divisors_mul, Nat.cast_mul, mul_inv,
    (divisorPhase_mult _).map_mul_of_coprime h',
    Real.log_mul (by exact_mod_cast hn : (n:ℝ) ≠ 0) (by exact_mod_cast hm : (m:ℝ) ≠ 0), mul_add, phase_add]
  ring

theorem divFT_factor (r : ℕ) (X : ℝ) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    divFT r X n t = ∏ p ∈ n.primeFactors, divFT r X (p ^ n.factorization p) t := by
  let f : ArithmeticFunction ℂ :=
    ⟨fun n => if n = 0 then 0 else divFT r X n t, by simp⟩
  have he {d : ℕ} (hd : d ≠ 0) : f d = divFT r X d t := ite_eq_right hd
  have hf : f.IsMultiplicative := by
    apply IsMultiplicative.iff_ne_zero.mpr
    refine ⟨by simp [he one_ne_zero, divFT, divPos, phase], ?_⟩
    intro a b ha hb hab
    rw [he (mul_ne_zero ha hb), he ha, he hb, divFT_mul r X ha hb hab]
  rw [← he hn, IsMultiplicative.multiplicative_factorization f hf hn, Finsupp.prod,
    Nat.support_factorization]
  refine prod_congr rfl fun p hp => he (pow_ne_zero _
    (Nat.prime_of_mem_primeFactors hp).ne_zero)

theorem divFT_prime (r : ℕ) (X : ℝ) {p : ℕ} (hp : p.Prime) (t : ℝ) :
    divFT r X p t = letter r (Real.log p / Real.log X) t := by
  rw [divFT, Nat.divisors_prime_pow hp, card_map, card_range, sum_map, letter,
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.Embedding.coeFn_mk, divPos, digit, Nat.cast_pow, Real.log_pow]
  congr 1
  ring

theorem shift_divFT (r : ℕ) (X : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∃ A, Shift A (divFT r X n) := by
  have hs : (n^r).divisors.Nonempty :=
    ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, pow_ne_zero _ hn⟩⟩
  refine ⟨_, shift_uniform _ hs (divPos r X n)
    (S := ∑ i ∈ (n^r).divisors, |divPos r X n i|) ?_⟩
  exact fun i hi => single_le_sum (f := fun d => |divPos r X n d|) (fun _ _ => abs_nonneg _) hi

end BeyondBox.DivisorPoisson
