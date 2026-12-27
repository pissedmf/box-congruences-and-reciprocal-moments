module

public import BeyondBox.MarkedComparison.PrimePiece
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Obtaining the maximal interval input from ordinary prime prefixes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

def primesTo (t : ℕ) := (Icc 1 t).filter Nat.Prime

def primeSlice (a b : ℕ) := (Ioc a b).filter Nat.Prime

def discrepancy (S : Finset ℕ) (d : ℕ) (s : ℤ) (e : ℕ) : ℝ :=
  ((S.filter fun p => bad d s e p).card : ℝ) - (S.card : ℝ) / Nat.totient e

theorem progression_sdiff {P Q : Finset ℕ} (h : P ⊆ Q) (d : ℕ) (s : ℤ) (e : ℕ) :
    discrepancy (Q \ P) d s e = discrepancy Q d s e - discrepancy P d s e := by
  have he : ((Q \ P).filter (bad d s e)) = (Q.filter (bad d s e)) \ (P.filter (bad d s e)) := by
    ext p
    simp only [mem_filter, mem_sdiff]
    tauto
  have hs : P.filter (bad d s e) ⊆ Q.filter (bad d s e) :=
    fun p hp => mem_filter.mpr ⟨h (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  unfold discrepancy
  rw [he,card_sdiff_of_subset hs,card_sdiff_of_subset h,
    Nat.cast_sub (card_le_card hs),Nat.cast_sub (card_le_card h),sub_div]
  ring

theorem slice_progression {a b : ℕ} (h : a ≤ b) (d : ℕ) (s : ℤ) (N : ℕ) :
    progressionError (primeSlice a b) d s N ≤
      progressionError (primesTo b) d s N + progressionError (primesTo a) d s N := by
  have hs : primesTo a ⊆ primesTo b := by
    intro p hp
    simp only [primesTo, mem_filter,mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1,hp.1.2.trans h⟩,hp.2⟩
  have he : primeSlice a b = primesTo b \ primesTo a := by
    ext p
    simp only [primeSlice,primesTo,mem_filter,mem_Icc,mem_Ioc,mem_sdiff]
    constructor
    · rintro ⟨⟨ha,hb⟩,hp⟩
      exact ⟨⟨⟨hp.pos,hb⟩,hp⟩,fun hx => ha.not_ge hx.1.2⟩
    · rintro ⟨⟨⟨h₁,h₂⟩,hp⟩,h₃⟩
      exact ⟨⟨lt_of_not_ge (fun hx => h₃ ⟨⟨h₁,hx⟩,hp⟩),h₂⟩,hp⟩
  rw [he]
  unfold progressionError
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  change |discrepancy (primesTo b \ primesTo a) d s e| ≤
    |discrepancy (primesTo b) d s e| + |discrepancy (primesTo a) d s e|
  rw [progression_sdiff hs]
  exact abs_sub _ _

theorem slice_cut (l u a b : ℕ) {m : ℕ} (hm : 0 < m) :
    subcell (primeSlice l u) m a b = primeSlice (max l (a/m)) (min u (b/m)) := by
  ext q
  simp only [primeSlice, subcell, mem_filter, mem_Ioc, max_lt_iff, le_min_iff,
    Nat.div_lt_iff_lt_mul hm, Nat.le_div_iff_mul_le hm]
  tauto

/-- A standard prime-count formulation of the external input, with
the main term centered at the actual number of primes. -/
def PrefixBV (s : ℤ) (r N : ℕ) (B : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ t ≤ 2*r, progressionError (primesTo t) d s N ≤ (r:ℝ)*B/2

theorem PrefixBV.maximal {s : ℤ} {r w j : ℕ} {B : ℝ} (h : PrefixBV s r (w^j) B)
    {l u : ℕ} (hu : u ≤ 2*r) (hB : 0 ≤ B) (X : ℕ) :
    MaximalBV (primeSlice l u) s r X w j B := by
  intro m h' a b hm hh _
  rw [slice_cut l u a b hm]
  have hv := (min_le_left u (b/m)).trans hu
  by_cases he : max l (a/m) ≤ min u (b/m)
  · exact (slice_progression he _ _ _).trans ((add_le_add
      (h _ (Nat.mul_pos hm hh) _ hv) (h _ (Nat.mul_pos hm hh) _ (he.trans hv))).trans_eq
        (by ring))
  · have hem : primeSlice (max l (a/m)) (min u (b/m)) = ∅ := by
      simp [primeSlice, Ioc_eq_empty_of_le (le_of_not_ge he)]
    rw [hem]
    simp [progressionError]
    positivity

end BeyondBox.MarkedComparison

namespace BeyondBox.MarkedComparison

open Real

def weightedPrefix (F : ℕ → ℝ) (t : ℕ) := ∑ n ∈ Icc 2 t, log n * F n

private theorem abel_aux {F : ℕ → ℝ} {t : ℕ} {D : ℝ} (ht : 2 ≤ t)
    (h : ∀ u ≤ t, |weightedPrefix F u| ≤ D) :
    |(∑ n ∈ Icc 2 t, F n) - weightedPrefix F t / log t| ≤
      D * ((log 2)⁻¹ - (log t)⁻¹) := by
  induction t,ht using Nat.le_induction with
  | base =>
    have h2 : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ) < 2)).ne'
    simp [weightedPrefix, h2]
  | succ t ht ih =>
    have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
    have hp : 0 < log t := log_pos (by linarith)
    have hlt : log t ≤ log ((t+1 : ℕ) : ℝ) :=
      log_le_log (by linarith) (by push_cast; linarith)
    have hq := hp.trans_le hlt
    have hd := sub_nonneg.mpr ((inv_le_inv₀ hq hp).mpr hlt)
    have hw : weightedPrefix F (t+1) = weightedPrefix F t + log ↑(t+1) * F (t+1) := by
      unfold weightedPrefix
      rw [sum_Icc_succ_top (Nat.le_succ_of_le ht)]
    rw [sum_Icc_succ_top (Nat.le_succ_of_le ht), hw]
    have he : (∑ n ∈ Icc 2 t, F n) + F (t+1) -
        (weightedPrefix F t + log ↑(t+1) * F (t+1)) / log ↑(t+1) =
        ((∑ n ∈ Icc 2 t, F n) - weightedPrefix F t / log t) +
          weightedPrefix F t * ((log t)⁻¹ - (log ↑(t+1))⁻¹) := by
      rw [add_div, mul_div_cancel_left₀ _ hq.ne', div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hd]
    exact (add_le_add (ih (fun u hu => h u (by omega)))
      (mul_le_mul_of_nonneg_right (h t (by omega)) hd)).trans_eq (by ring)

theorem abel_prime_count {F : ℕ → ℝ} {t : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ u ≤ t, |weightedPrefix F u| ≤ D) :
    |∑ n ∈ Icc 2 t, F n| ≤ D / log 2 := by
  by_cases ht : 2 ≤ t
  · have hp : 0 < log t := log_pos (by exact_mod_cast (show 1 < t from ht))
    refine (le_of_eq (congrArg abs (sub_add_cancel _ (weightedPrefix F t / log t)).symm)).trans ?_
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_nonneg hp.le]
    exact (add_le_add (abel_aux ht h)
      (div_le_div_of_nonneg_right (h t le_rfl) hp.le)).trans_eq (by simp only [div_eq_mul_inv]; ring)
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge ht),sum_empty,abs_zero]
    exact div_nonneg hD (Real.log_nonneg (by norm_num))

end BeyondBox.MarkedComparison
