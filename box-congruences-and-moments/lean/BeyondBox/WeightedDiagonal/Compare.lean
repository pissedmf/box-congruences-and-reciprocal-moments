module

public import BeyondBox.WeightedDiagonal.Jacobian
public import BeyondBox.WeightedDiagonal.Cluster
public import BoxMoments.Vojta.Specialization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A geometric model and the logarithmic comparison
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open BoxMoments.Geometry MvPolynomial

abbrev Point (k : ℕ) := Fin (3*k) → ℤ

/-- Data at one good prime. The generators compute the local order of the principalized ideal. The second is local
height comparison for an effective divisor. -/
def LocalData {k t : ℕ} (x : Fin (t+1) → Point k) (p : ℕ) (hE B : ℝ) : Prop :=
  ∃ (r : ℕ) (a e m : Fin r → ℕ),
    (∀ i, 0 < a i ∧ DivisorChart (weight k) t (a i) (e i)) ∧
    (∀ q : ℕ, (∀ (j : Fin t) (i : Fin (3*k)), (p : ℤ)^q ∣
      (x j.succ i - x 0 i)^(if weight k i = 3 then 1 else 3 : ℕ)) →
        q ≤ ∑ i, a i * m i) ∧
    ((∑ i, e i * m i : ℕ) : ℝ) * Real.log p ≤ hE + B

theorem local_lower {k t p : ℕ} {hE B : ℝ} {x : Fin (t+1) → Point k}
    (h : LocalData x p hE B)
    (hm : ∀ i j, Matches (weight k) p (x i) (x j)) :
    (5 * (k : ℝ) * t - 3) * Real.log p ≤ hE + B := by
  obtain ⟨r,a,e,m,hc,ht,he⟩ := h
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg p)) he
  have h₃ : 3 ≤ ∑ i, a i * m i := by
    apply ht
    intro j i
    have hpow := pow_dvd_pow_of_dvd (hm 0 j.succ i) (if weight k i = 3 then 1 else 3 : ℕ)
    rw [← pow_mul, show weight k i * (if weight k i = 3 then 1 else 3 : ℕ) = 3 by
      unfold weight; split <;> decide] at hpow
    exact hpow
  have hu := contact_discrepancy (weight_sum k) a e m hc h₃
  rw [sub_le_iff_le_add]
  exact_mod_cast Nat.sub_le_iff_le_add.mp hu

/-- Heights and contact data, without the truncated inequality. The
antecedents of `place` express that the common weighted residue lies in
the affine complement of the boundary at a good prime. -/
structure Reading {k t : ℕ} (Y : FixedPair) (N : Point k → ℕ)
    (x : Fin (t+1) → Point k) (y : InteriorPoint Y.π Y.D)
    (H A B : ℝ) (P₀ : ℕ) where
  exceptional : ℝ
  ample : Y.hA y ≤ A * Real.log H + B
  canonical : ((-6+1+9) * k * (t+1 : ℝ)) * Real.log H + exceptional ≤ Y.hKD y + B
  contact : ∀ p ∈ Y.contacts y, ∃ i, p ∣ N (x i)
  place : ∀ p : ℕ, p.Prime → P₀ < p → (∀ i, ¬ p ∣ N (x i)) →
    (∀ i j, Matches (weight k) p (x i) (x j)) → LocalData x p exceptional B

/-- For each fixed number of copies, supply a compatible projective pair
and the geometric comparison on a nonempty principal affine open. -/
structure Resolution {k : ℕ} (S : ℝ → Finset (Point k)) (N : Point k → ℕ)
    (t : ℕ) where
  Y : FixedPair
  presentation : BoxMoments.Vojta.Presentation Y
  P₀ : ℕ
  A : ℝ
  B : ℝ
  lift : ∀ Z : Set Y.X, IsClosed Z → Z ≠ Set.univ →
    ∃ P : MvPolynomial (Fin ((t+1)*(3*k))) ℤ, P ≠ 0 ∧
      ∀ H : ℝ, 1 ≤ H → ∀ x : Fin (t+1) → Point k, (∀ i, x i ∈ S H) →
      eval (flatten x) P ≠ 0 →
      ∃ y, Y.point y ∉ Z ∧ Nonempty (Reading Y N x y H A B P₀)

end BeyondBox.WeightedDiagonal

namespace BeyondBox.WeightedDiagonal

open MvPolynomial BoxMoments.Geometry
variable {k t p L : ℕ} {A B C H δ : ℝ}

theorem choose_copies (k : ℕ) (hδ : 0 < δ) :
    ∃ t : ℕ, 1 ≤ t ∧ 5 * k + 5 ≤ (t + 1 : ℝ) * δ := by
  obtain ⟨t,ht⟩ := exists_nat_gt ((5*k + 5 : ℝ) / δ)
  exact ⟨t+1, by omega, by push_cast; linarith [(div_lt_iff₀ hδ).mp ht]⟩

theorem choose_error (A : ℝ) :
    ∃ η : ℚ, 0 < η ∧ (η : ℝ) * A ≤ 1 := by
  obtain ⟨η,hη,h⟩ := exists_rat_btwn (show (0 : ℝ) < 1 / (|A|+1) by positivity)
  refine ⟨η, by exact_mod_cast hη, ?_⟩
  have hi : (η : ℝ) * A ≤ η * (|A|+1) := by
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) hη.le
  exact hi.trans ((lt_div_iff₀ (by positivity)).mp h).le

theorem log_upper {N : Point k → ℕ} {x : Fin (t+1) → Point k}
    {Y : FixedPair} {y : InteriorPoint Y.π Y.D} {P₀ : ℕ}
    (r : Reading Y N x y H A B P₀)
    (hH : 1 ≤ H) (hx : ∀ i, 0 < N (x i))
    (hr : ∀ i, Real.log (rad (N (x i))) ≤ (9*k - δ) * Real.log H)
    {η : ℚ} (he : 0 < η) (he' : (η : ℝ) * A ≤ 1)
    (hv : Y.hKD y ≤ Y.count y + (η : ℝ) * Y.hA y + C) :
    r.exceptional ≤ (((t+1 : ℝ) * (5*k - δ)) + 1) * Real.log H + (C + η*B + B) := by
  have he₀ : 0 < (η : ℝ) := by exact_mod_cast he
  have hc : Y.count y ≤ (t+1 : ℝ) * ((9*k - δ) * Real.log H) := by
    refine (contacts_le _ hx _ (Y.prime y) r.contact).trans ?_
    refine (sum_le_sum (s := univ) (fun i _ => hr i)).trans_eq ?_
    simp
  have ha := mul_le_mul_of_nonneg_left r.ample he₀.le
  have hl := mul_le_mul_of_nonneg_right he' (Real.log_nonneg hH)
  linarith only [hv,ha,hl,hc,r.canonical]

theorem log_lower {hE : ℝ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hH : 1 ≤ H) (hp : H ≤ (p : ℝ) * L) (hL : 0 < L)
    (h : (5 * (k : ℝ) * t - 3) * Real.log p ≤ hE + B) :
    (5 * (k : ℝ) * t - 3) * Real.log H ≤
      hE + B + (5 * (k : ℝ) * t - 3) * Real.log L := by
  have hpos : 0 < H := by linarith
  have hp' : 0 < (p : ℝ) := pos_of_mul_pos_left (hpos.trans_le hp) (by positivity)
  have hh := Real.log_le_log hpos hp
  rw [Real.log_mul hp'.ne' (by positivity)] at hh
  have hkt : (1 : ℝ) ≤ k * (t : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos hk ht))
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 5 * (k : ℝ) * t - 3 by linarith)
  linarith only [h,hh']

end BeyondBox.WeightedDiagonal
