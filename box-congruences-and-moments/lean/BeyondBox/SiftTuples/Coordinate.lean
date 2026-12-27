module

public import BeyondBox.SiftTuples.Mass
public import Mathlib.Data.Fintype.BigOperators
public import BeyondBox.SiftTuples.Rankin

/-!
# A uniform comparison of the full geometric and Liouville record in one coordinate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

/-- One full valuation and sign record. -/
abbrev Single (P : Finset ℕ) (C : ℕ) := Exps P C × Bool

def encode (P : Finset ℕ) (C n : ℕ) : Single P C :=
  (fun p => ⟨min (n.factorization p.val) C, Nat.lt_succ_of_le (min_le_right _ _)⟩,
    decide (Lio n < 0))

def singleLaw {P : Finset ℕ} {C : ℕ} (x : Single P C) : ℝ := geoLaw P C x.1 / 2

theorem singleLaw_sum (P : Finset ℕ) (C : ℕ) : ∑ x : Single P C, singleLaw x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [singleLaw, Fintype.sum_bool, add_halves, geoLaw_sum]

theorem encode_iff {P : Finset ℕ} {C n : ℕ} (hn : 0 < n) (hc : n ≤ C)
    (x : Single P C) :
    encode P C n = x ↔
      Lio n = bit x.2 ∧ ∀ p ∈ P, n.factorization p = profile x.1 p := by
  rcases x with ⟨e, σ⟩
  have hσ : decide (Lio n < 0) = σ ↔ Lio n = bit σ := by
    have h := lio_abs hn.ne'
    rcases le_total 0 (Lio n) with hx | hx
    · rw [abs_of_nonneg hx] at h
      cases σ <;> norm_num [bit, h]
    · rw [abs_of_nonpos hx] at h
      have h' : Lio n = -1 := by linarith
      cases σ <;> norm_num [bit, h']
  simp only [encode, Prod.mk.injEq, hσ]
  rw [and_comm]
  apply and_congr_right
  intro _
  rw [funext_iff]
  constructor
  · intro he p hp
    have hx := congrArg Fin.val (he ⟨p,hp⟩)
    simpa [profile, hp, min_eq_left ((Nat.factorization_lt p hn.ne').le.trans hc)] using hx
  · intro he p
    apply Fin.ext
    simpa [profile, p.property,
      min_eq_left ((Nat.factorization_lt p.val hn.ne').le.trans hc)] using he p.val p.property

def empirical (a b : ℕ) (P : Finset ℕ) (C : ℕ) : Single P C → ℝ :=
  push (Ioc a b) (encode P C) (fun _ => 1)

theorem empirical_eq {a b : ℕ} {P : Finset ℕ} {C : ℕ} (hc : b ≤ C) (x : Single P C) :
    empirical a b P C x = atom a b P (profile x.1) x.2 := by
  rw [empirical, push_one]
  unfold atom
  congr 2
  ext n
  simp only [mem_filter]
  apply and_congr_right
  intro hn
  obtain ⟨hn₁, hn₂⟩ := mem_Ioc.mp hn
  exact encode_iff (lt_of_le_of_lt (Nat.zero_le _) hn₁) (hn₂.trans hc) x

theorem empirical_total {a b : ℕ} (hab : a ≤ b) (P : Finset ℕ) (C : ℕ) :
    ∑ x, empirical a b P C x = b - (a : ℝ) := by
  unfold empirical
  rw [push_total, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc, Nat.cast_sub hab]

def comparisonError (P : Finset ℕ) (a b D j : ℕ) (δ s : ℝ) : ℝ :=
  2 * (2 * atomError P a b D j δ / density P + (b - (a : ℝ)) * tailBudget P D s)

/-- The error is measured against the enclosing interval, also when a subinterval
is empty. Neither the number of atoms nor the cap appears in the bound. -/
theorem coordinate_comparison {P : Finset ℕ} {a b C D t j : ℕ} {δ s : ℝ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hab : a ≤ b) (hc : b ≤ C)
    (hd : 0 < D) (hD : D < 2 ^ C)
    (hδ : 0 ≤ δ) (hl : LiouvilleInput t δ) (ht : quotientRange P a D t j)
    (hs : 0 ≤ s) (hu : ∀ p ∈ P, (p : ℝ) ^ s ≤ 3/2) :
    (∑ x : Single P C, |empirical a b P C x - (b - (a : ℝ)) * singleLaw x|) ≤
      comparisonError P a b D j δ s := by
  let A := univ.filter (fun x : Single P C => smoothPart x.1 ≤ D)
  have hρ := density_pos hp
  have hH : 0 ≤ b - (a : ℝ) := sub_nonneg.mpr (by exact_mod_cast hab)
  unfold comparisonError
  refine core_error A (fun x => ?_) (fun x => ?_) (empirical_total hab P C)
    (singleLaw_sum P C) ?_ ?_ ?_
  · rw [empirical, push_one]
    positivity
  · exact div_nonneg (geoLaw_nonneg hp _) (by norm_num)
  · unfold atomError
    positivity
  · intro x hx
    have hg := (mem_filter.mp hx).2
    have h := atom_bound hp hab hδ hl ht (profile x.1) x.2 hg
    rw [empirical_eq hc, singleLaw, geoLaw_exact hp hD hg, smoothPart]
    have hz : density P ≠ 0 := hρ.ne'
    rw [show 2 * atomError P a b D j δ / density P *
        (density P / (part P (profile x.1) : ℝ) / 2) =
        atomError P a b D j δ / part P (profile x.1) by field_simp]
    convert h using 3
    ring
  · have he : (∑ x ∈ Aᶜ, singleLaw x) =
        ∑ x : Exps P C with D < smoothPart x, geoLaw P C x := by
      conv_lhs => rw [← univ_inter Aᶜ, ← filter_mem_eq_inter]
      simp only [A, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
        mem_compl, mem_filter, mem_univ, true_and, not_le, singleLaw]
      refine sum_congr rfl fun x _ => ?_
      split <;> ring
    refine le_trans ?_ (he.trans_le (smooth_tail hp hs hu C hd))
    exact le_of_eq (by congr 12; exact Subsingleton.elim _ _)

end BeyondBox.SiftTuples
