module

public import BeyondBox.MovingSupports.Average
public import BeyondBox.MovingSupports.Draws
public import Mathlib.Data.ZMod.Basic

/-!
# Extracting many good points of bounded residue multiplicity
-/

@[expose] public section


noncomputable section

open Finset
open scoped Classical BigOperators

namespace BeyondBox.MovingSupports

variable {P R : Type}

/-- Equality of reductions at distinct good original sites. -/
def collision (good : P → Prop) (r : P → R) (x y : P) :=
  good x ∧ good y ∧ r x = r y ∧ x ≠ y

def heavy (A : Finset P) (good : P → Prop) (r : P → R) (K : ℝ) (p : ℕ) (x : P) :=
  1 / (2*K*p) ≤ 𝔼 y : A, bit (collision good r x y)

/-- Retaining only light points loses at most a factor two in the
multiplicity threshold to account for the omitted diagonal. -/
theorem light_bound [DecidableEq R] {A T : Finset P} (hs : T ⊆ A) (good : P → Prop)
    (r : P → R) {K : ℝ} {p : ℕ} (hK : 0 < K) (hp : 0 < p)
    (hL : 2*K*p ≤ (A.card : ℝ))
    (hT : ∀ x ∈ T, good x ∧ ¬heavy A good r K p x)
    (x : P) (hx : x ∈ T) :
    (((T.filter (fun y ↦ r x = r y)).card : ℝ)) ≤ A.card / (K*p) := by
  have hA : 0 < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hL
  let U := A.filter (collision good r x)
  have hsub : T.filter (fun y ↦ r x = r y) ⊆ insert x U := by
    intro y hy
    obtain ⟨hy,hr⟩ := mem_filter.mp hy
    by_cases he : y = x
    · exact mem_insert.mpr (.inl he)
    exact mem_insert.mpr (.inr (mem_filter.mpr
      ⟨hs hy,(hT x hx).1,(hT y hy).1,hr,Ne.symm he⟩))
  have hl : (𝔼 y : A, bit (collision good r x y)) < 1 / (2*K*p) :=
    lt_of_not_ge (hT x hx).2
  rw [avg_bit A (collision good r x)] at hl
  have hq : (U.card : ℝ) < 1 / (2*K*p) * A.card := (div_lt_iff₀ hA).mp hl
  calc
    _ ≤ (U.card:ℝ)+1 := by
      exact_mod_cast (card_le_card hsub).trans (card_insert_le _ _)
    _ ≤ 1/(2*K*p)*A.card + A.card/(2*K*p) :=
      add_le_add hq.le ((one_le_div (by positivity)).mpr hL)
    _ = _ := by ring

theorem light_selection [DecidableEq R] {A : Finset P} (ha : 0 < (A.card : ℝ))
    (good : P → Prop) (r : P → R) {K : ℝ} {p : ℕ}
    (hK : 0 < K) (hp : 0 < p) (hL : 2*K*p ≤ (A.card : ℝ))
    (hh : (𝔼 x : A, bit (¬(good x ∧ ¬heavy A good r K p x))) ≤ 1/2) :
    ∃ T ⊆ A, A.card ≤ 2*T.card ∧ (∀ x ∈ T, good x) ∧
      ∀ x ∈ T, ((T.filter (fun y ↦ r x = r y)).card : ℝ) ≤ 2*T.card / (K*p) := by
  let Q (x) := good x ∧ ¬heavy A good r K p x
  let T := A.filter Q
  have hs : T ⊆ A := filter_subset _ _
  have hc : A.card ≤ 2*T.card := retain_half ha Q hh
  have hq (x) (hx : x ∈ T) : Q x := (mem_filter.mp hx).2
  refine ⟨T,hs,hc,fun x hx ↦ (hq x hx).1,fun x hx ↦ ?_⟩
  refine (light_bound hs good r hK hp hL hq x hx).trans ?_
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end BeyondBox.MovingSupports

end

/-!
## Affine chart values, rational coordinates and collision costs
-/


noncomputable section

open Finset Real
open scoped Classical BigOperators

namespace BeyondBox.MovingSupports

variable {P : Type} {N : ℕ}

/-- Good reduction and one tangent direction at a smooth point. -/
structure Reductions (P : Type) (N : ℕ) where
  good : ℕ → P → Prop
  point : (p : ℕ) → P → Fin N → ZMod p
  tangent : (p : ℕ) → P → Fin N → ZMod p

variable {A : Finset P} {primes : Finset ℕ} {R : Reductions P N} {X C : ℝ}

/-- Integral homogeneous representatives, primitive away from the bad
places. The last integer records a fixed principal open and denominators. -/
structure Chart (R : Reductions P N) (A : Finset P)
    (primes : Finset ℕ) (X C : ℝ) where
  den : P → ℤ
  num : P → Fin N → ℤ
  den_ne : ∀ x ∈ A, den x ≠ 0
  den_bound : ∀ x ∈ A, |(den x : ℝ)| ≤ X^C
  num_bound : ∀ x ∈ A, ∀ j, |(num x j : ℝ)| ≤ X^C
  distinct : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
    ∃ j, num x j * den y ≠ num y j * den x
  unit : ∀ p ∈ primes, ∀ x ∈ A, R.good p x → (den x : ZMod p) ≠ 0
  reduce : ∀ p ∈ primes, ∀ x ∈ A, R.good p x → ∀ j,
    (num x j : ZMod p) = (den x : ZMod p) * R.point p x j
  open_value : ∀ x ∈ A, ∃ z : ℤ, z ≠ 0 ∧ |(z:ℝ)| ≤ X^C ∧
    ∀ p ∈ primes, ¬R.good p x → (p:ℤ) ∣ z

namespace Chart

variable (B : Chart R A primes X C)

def coord (x : P) (j : Fin N) : ℚ := (B.num x j : ℚ) / B.den x

theorem bad_cost (B : Chart R A primes X C) (hp : ∀ p ∈ primes, p.Prime)
    (hX : 0 < X) (x : P) (hx : x ∈ A) :
    (∑ p ∈ primes, bit (¬R.good p x) * log p) ≤ C * log X := by
  obtain ⟨z,hz,hz',hd⟩ := B.open_value x hx
  refine (log_bad hp _ hz hd).trans ?_
  exact (log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hz)) hz').trans_eq (log_rpow hX _)

theorem collision_cost (B : Chart R A primes X C) (hp : ∀ p ∈ primes, p.Prime)
    (hX : 2 ≤ X) (hC : 0 ≤ C) (x : P) (hx : x ∈ A) (y : P) (hy : y ∈ A) :
    (∑ p ∈ primes, bit (collision (R.good p) (R.point p) x y) * log p) ≤
      (2*C+1) * log X := by
  have h0 : 0 < X := by linarith
  by_cases he : x = y
  · have hlog : 0 ≤ log X := log_nonneg (by linarith)
    have hz (p : ℕ) : ¬collision (R.good p) (R.point p) x y := fun h ↦ h.2.2.2 he
    simp only [bit_of_not (hz _),zero_mul,sum_const_zero]
    positivity
  obtain ⟨j,hj⟩ := B.distinct x hx y hy he
  let z := B.num x j * B.den y - B.num y j * B.den x
  have hz : z ≠ 0 := sub_ne_zero.mpr hj
  have hd (p) (h : p ∈ primes) (hr : collision (R.good p) (R.point p) x y) :
      (p:ℤ) ∣ z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [z,Int.cast_sub,Int.cast_mul,B.reduce p h _ hx hr.1,
      B.reduce p h _ hy hr.2.1,hr.2.2.1]
    ring
  refine (log_bad hp _ hz hd).trans ?_
  have hsize : |(z : ℝ)| ≤ X^(2*C+1) := by
    simp only [z,Int.cast_sub,Int.cast_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    calc
      _ ≤ X^C * X^C + X^C * X^C := by
        gcongr
        · exact B.num_bound x hx j
        · exact B.den_bound y hy
        · exact B.num_bound y hy j
        · exact B.den_bound x hx
      _ = X^C * X^C * 2 := by ring
      _ ≤ X^C * X^C * X := mul_le_mul_of_nonneg_left hX (by positivity)
      _ = X^(2*C+1) := by rw [rpow_add h0,rpow_one,two_mul,rpow_add h0]
  exact (log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hz)) hsize).trans_eq (log_rpow h0 _)

end Chart
end BeyondBox.MovingSupports

end
