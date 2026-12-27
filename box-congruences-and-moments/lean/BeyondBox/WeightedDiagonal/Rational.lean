module

public import Mathlib.Tactic.FinCases
public import BeyondBox.WeightedDiagonal.Arithmetic
public import BeyondBox.WeightedDiagonal.Values

/-!
# The rational box and fixed congruences for the quintic
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open Icosahedron SquareAlgebra Filter

/-- The chosen branch sign is negative. Elsewhere we give the value zero,
so that every positive fibre has one fixed signed branch value. -/
def value (x : Point 1) : ℕ := (-R (x 0) (x 1) (x 2)).toNat

structure Near (ε H : ℝ) (x : Point 1) : Prop where
  d : |(x 0 : ℝ) / H - 1| < ε
  u : |(x 1 : ℝ) / H| < ε
  v : |(x 2 : ℝ) / H^3 - 2| < ε

def Region (ε : ℝ) : Prop := ∀ d u v : ℝ, |d - 1| < ε → |u| < ε → |v - 2| < ε →
    0 < d ∧ 7000 < -R d u v ∧ -R d u v < 7200 ∧ FiveReal (u/d) (v/d^3)

theorem region_exists : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ Region ε := by
  obtain ⟨ε,hε,h⟩ := good_box
  exact ⟨min ε 1,lt_min hε zero_lt_one,min_le_right _ _,fun d u v hd hu hv =>
    h d u v (lt_of_lt_of_le hd (min_le_left _ _))
      (lt_of_lt_of_le hu (min_le_left _ _)) (lt_of_lt_of_le hv (min_le_left _ _))⟩

theorem near_inBox {ε H : ℝ} (hε : ε ≤ 1) (hH : 0 < H) {x : Point 1} (h : Near ε H x) :
    InBox (weight 1) 3 H x := by
  have aux (z : ℤ) (A : ℝ) (ha : 0 < A) (h' : |(z : ℝ)/A| ≤ 3) :
      |(z : ℝ)| ≤ 3 * A := by
    rw [abs_div, abs_of_pos ha] at h'
    exact (div_le_iff₀ ha).mp h'
  intro i
  norm_num only [Nat.cast_ofNat]
  fin_cases i
  · change |(x 0 : ℝ)| ≤ 3 * H^(weight 1 0)
    rw [show weight 1 0 = 1 by decide,pow_one]
    apply aux _ _ hH
    rw [abs_le]
    constructor <;> linarith [abs_lt.mp h.d]
  · change |(x 1 : ℝ)| ≤ 3 * H^(weight 1 1)
    rw [show weight 1 1 = 1 by decide,pow_one]
    exact aux _ _ hH (by linarith [h.u])
  · change |(x 2 : ℝ)| ≤ 3 * H^(weight 1 2)
    rw [show weight 1 2 = 3 by decide]
    apply aux _ _ (by positivity)
    rw [abs_le]
    constructor <;> linarith [abs_lt.mp h.v]

theorem near_value {ε H : ℝ} (hε : Region ε) (hH : 0 < H) {x : Point 1} (h : Near ε H x) :
    R (x 0) (x 1) (x 2) < 0 ∧
    FiveReal ((x 1 : ℝ) / x 0) ((x 2 : ℝ) / (x 0 : ℝ)^3) ∧
    7000 * H^9 < (value x : ℝ) ∧ (value x : ℝ) < 7200 * H^9 := by
  obtain ⟨_,hl,hu,hr⟩ := hε _ _ _ h.d h.u h.v
  rw [div_div_div_cancel_right₀ hH.ne',div_pow,
    div_div_div_cancel_right₀ (pow_ne_zero _ hH.ne')] at hr
  have hp : 0 < H^9 := by positivity
  have hs := R_scale hH.ne' (x 0) (x 1) (x 2)
  have hl' : 7000 * H^9 < -((R (x 0) (x 1) (x 2) : ℤ) : ℝ) := by
    linarith only [hs,mul_lt_mul_of_pos_left hl hp]
  have hn : R (x 0) (x 1) (x 2) < 0 := by
    exact_mod_cast (show ((R (x 0) (x 1) (x 2) : ℤ) : ℝ) < 0 by linarith)
  have hv : (value x : ℝ) = -((R (x 0) (x 1) (x 2) : ℤ) : ℝ) := by
    exact_mod_cast (show (value x : ℤ) = -R (x 0) (x 1) (x 2) by unfold value; omega)
  rw [hv]
  exact ⟨hn,hr,hl',by linarith only [hs,mul_lt_mul_of_pos_left hu hp]⟩

/-- Local descriptions of the chosen integral box and the sieving primes.
At each fixed bad prime the indicated branch value must be a unit. -/
structure RationalBox (a : ℕ) (ε : ℝ) where
  B : ℝ → Finset (Point 1)
  sieve : SieveData B value
  arch : ∀ᶠ H : ℝ in atTop, ∀ x ∈ B H, Near ε H x
  conditions : ∀ H x, x ∈ B H → Congruences a (x 0) (x 1) (x 2)
  detect : ∀ H x, x ∈ B H → ∀ p : ℕ, p.Prime → p ∣ value x →
    5 < p ∧ ∃ i : sieve.I, sieve.q i = p ∧ sieve.ord i x = (value x).factorization p ∧
      ((p : ℤ) ∣ x 0 * J (x 0) (x 1) → i ∈ sieve.support (sieve.base x))
  splitting : ∀ H x, x ∈ B H → Irreducible (specialization 2 (x 0) (x 1) (x 2)) →
    Nonempty (Splitting (x 0) (x 1) (x 2))
  models : ∀ t : ℕ, 1 ≤ t → Nonempty (Resolution sieve.screened value t)
  twists : TwistData value value

variable {a : ℕ} {ε : ℝ}

def RationalBox.parameterBox (D : RationalBox a ε) (hε : ε ≤ 1) (h : Region ε) :
    ParameterBox value id 7000 7200 where
  B := D.B
  K := 3
  sieve := D.sieve
  models := D.models
  twists := D.twists
  size := by
    filter_upwards [D.arch,eventually_gt_atTop (0 : ℝ)] with H hB hH x hx
    obtain ⟨_,_,hl,hu⟩ := near_value h hH (hB x hx)
    exact ⟨near_inBox hε hH (hB x hx),
      Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hl),hl.le,hu.le⟩

theorem RationalBox.good (D : RationalBox a ε) (ha : a = 1 ∨ a = 3) (h : Region ε) :
    ∀ᶠ H : ℝ in atTop, ∀ x ∈ D.B H, D.sieve.Clean x →
      Squarefree (value x) ∧ value x % 4 = a ∧ Realizes (value x) := by
  filter_upwards [D.arch,eventually_gt_atTop (0 : ℝ)] with H hB hH x hx hc
  obtain ⟨hn,hr,_⟩ := near_value h hH (hB x hx)
  have he : value x = branch (x 0) (x 1) (x 2) := by unfold value branch; omega
  rw [he]
  refine arithmetic_result ha (D.conditions H x hx) hn hr ?_ (D.splitting H x hx)
  rw [← he]
  intro p hp hd
  obtain ⟨hl,i,_,hi,hj⟩ := D.detect H x hx p hp hd
  have hpos : 1 ≤ (value x).factorization p :=
    (hp.dvd_iff_one_le_factorization (by unfold value; omega)).mp hd
  have h₁ : ¬1 < D.sieve.ord i x := fun h' => hc i (Or.inl h')
  refine ⟨hl,?_,by omega⟩
  exact fun h' => hc i (Or.inr ⟨hj h',by omega⟩)

end BeyondBox.WeightedDiagonal
