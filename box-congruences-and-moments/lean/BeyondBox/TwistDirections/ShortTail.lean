module

public import BeyondBox.TwistDirections.Sieve
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp

/-!
# Omitted square divisors in the short range
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistDirections

theorem reciprocal_tail (s : Finset ℕ) {A : ℝ} (ha : 0 < A)
    (h : ∀ k ∈ s, A ≤ (k:ℝ)) :
    (∑ k ∈ s, 1 / (k:ℝ)^2) ≤ 2/A := by
  induction s using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · let m := s.min' hs
      have hm : m ∈ s := min'_mem _ _
      have hma := h m hm
      have hm0 := ha.trans_le hma
      have hm1 : 1 ≤ (m:ℝ) := by
        have hp : 0 < m := by exact_mod_cast hm0
        exact_mod_cast Nat.succ_le_of_lt hp
      have he : ∀ k ∈ s.erase m, (m:ℝ)+1 ≤ (k:ℝ) := by
        intro k hk
        obtain ⟨hne,hk'⟩ := mem_erase.mp hk
        have hle : m < k := lt_of_le_of_ne (min'_le _ _ hk') hne.symm
        exact_mod_cast Nat.succ_le_of_lt hle
      have hh := ih (s.erase m) (erase_ssubset hm) (show (0:ℝ) < m+1 by positivity) he
      rw [← add_sum_erase _ _ hm]
      refine (add_le_add le_rfl hh).trans (le_trans ?_ (div_le_div_of_nonneg_left
        (by norm_num : (0:ℝ) ≤ 2) ha hma))
      field_simp
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
      positivity

/-- If the coprime linear and cubic factors have a large square divisor
in their product, one of the factors has a square divisor beyond the square-root cutoff. -/
theorem split_large_square {a b k : ℕ} {A : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hd : k^2 ∣ a*b) (hA : 0 < A) (hk : A^2 < (k:ℝ)) :
    ∃ q : ℕ, A < (q:ℝ) ∧ (q^2 ∣ a ∨ q^2 ∣ b) := by
  obtain ⟨u,d,hu,hs⟩ := exists_sq_mul_squarefree a
  obtain ⟨v,e,hv,ht⟩ := exists_sq_mul_squarefree b
  have hp : 0 < u*v := by
    have hu' : u ≠ 0 := by intro h; simp [h] at hu; omega
    have hv' : v ≠ 0 := by intro h; simp [h] at hv; omega
    positivity
  have hde : d.Coprime e := Nat.Coprime.of_dvd
    (hu ▸ dvd_mul_left _ _) (hv ▸ dvd_mul_left _ _) hc
  have hsf : Squarefree (d*e) := Nat.squarefree_mul_iff.mpr ⟨hde,hs,ht⟩
  have he : a*b = d*e*(u*v)^2 := by rw [← hu, ← hv]; ring
  have hk' : 0 < k := by exact_mod_cast lt_of_le_of_lt (sq_nonneg _) hk
  rw [he,square_divisibility hsf hp hk'] at hd
  have hle : (k:ℝ) ≤ u*(v:ℝ) := by exact_mod_cast Nat.le_of_dvd hp hd
  by_cases hlu : A < (u:ℝ)
  · exact ⟨u,hlu,Or.inl (hu ▸ dvd_mul_right _ _)⟩
  · refine ⟨v, ?_, Or.inr (hv ▸ dvd_mul_right _ _)⟩
    by_contra! hv'
    exact hk.not_ge (hle.trans (by simpa [sq] using mul_le_mul (le_of_not_gt hlu) hv' (Nat.cast_nonneg _) hA.le))

theorem short_tail {Y : Type*} (s : Finset Y) (a b k : Y → ℕ)
    {A Q M H : ℝ} (hA : 0 < A) (hQ : 0 < Q) (hM : 0 ≤ M)
    (hc : ∀ y ∈ s, 0 < a y ∧ 0 < b y ∧ (a y).Coprime (b y))
    (hd : ∀ y ∈ s, (k y)^2 ∣ a y*b y ∧ A^2 < (k y:ℝ))
    (hg : ∀ y ∈ s, (a y:ℝ) ≤ Q^2 ∧ (b y:ℝ) ≤ Q^2)
    (hcrowd : ∀ q : ℕ, A < (q:ℝ) →
      ((s.filter fun y => q^2 ∣ a y ∨ q^2 ∣ b y).card:ℝ) ≤ M * (1 + H^2 * (1/(q:ℝ)^2))) :
    (s.card:ℝ) ≤ M * (Q + H^2 * (2/A)) := by
  let I := (Icc 1 ⌊Q⌋₊).filter fun q : ℕ => A < (q:ℝ)
  let t := fun q => s.filter fun y => q^2 ∣ a y ∨ q^2 ∣ b y
  have hs : s ⊆ I.biUnion t := by
    intro y hy
    obtain ⟨ha,hb,hcop⟩ := hc y hy
    obtain ⟨q,hq,hdiv⟩ := split_large_square ha hb hcop (hd y hy).1 hA (hd y hy).2
    have hq2 : (q:ℝ)^2 ≤ Q^2 := by
      rcases hdiv with h|h
      · exact le_trans (by exact_mod_cast Nat.le_of_dvd ha h) (hg y hy).1
      · exact le_trans (by exact_mod_cast Nat.le_of_dvd hb h) (hg y hy).2
    have hq0 : 0 < q := by exact_mod_cast hA.trans hq
    have hql : (q:ℝ) ≤ Q := by nlinarith
    exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨hq0,Nat.le_floor hql⟩,hq⟩,
      mem_filter.mpr ⟨hy,hdiv⟩⟩
  have hI : (I.card:ℝ) ≤ Q := by
    have hle : I.card ≤ ⌊Q⌋₊ := by
      refine (card_filter_le ..).trans ?_
      simp [Nat.card_Icc]
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hQ.le)
  have hsum : (s.card:ℝ) ≤ ∑ q ∈ I, ((t q).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans card_biUnion_le
  refine (hsum.trans (sum_le_sum fun q hq => hcrowd q (mem_filter.mp hq).2)).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add hI (mul_le_mul_of_nonneg_left
    (reciprocal_tail I hA fun _ h => (mem_filter.mp h).2.le) (sq_nonneg _))) hM

end BeyondBox.TwistDirections
