module

public import BeyondBox.GranvilleTwists.Bounds
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Real.Sqrt

/-!
# Rational parametrizations and Mordell--Weil lattices
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

variable {A : Type*} {U : Set A} {P : ℝ → A → Prop}

/-- A box of integer lattice points, with a finite torsion coordinate. -/
theorem integer_box {r t : ℕ} (e : A → Fin t × (Fin r → ℤ))
    (inj : Set.InjOn e U) (S : Finset A) {B : ℝ} (hb : 1 ≤ B)
    (h : ∀ x ∈ S, x ∈ U ∧ ∀ i, (((e x).2 i).natAbs:ℝ) ≤ B) :
    (S.card : ℝ) ≤ t * (3*B)^r := by
  let n := ⌊B⌋₊
  let J := Icc (-(n:ℤ)) n
  have hJ (x : ↥S) (i : Fin r) : (e x.val).2 i ∈ J := by
    have he : (((e x.val).2 i).natAbs:ℤ) ≤ n := by
      exact_mod_cast (show ((e x.val).2 i).natAbs ≤ n from
        Nat.le_floor ((h x.val x.property).2 i))
    exact mem_Icc.mpr (abs_le.mp (by simpa using he))
  let f : ↥S → Fin t × (Fin r → ↥J) :=
    fun x ↦ ((e x.val).1, fun i ↦ ⟨_, hJ x i⟩)
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    refine inj (h _ x.property).1 (h _ y.property).1 (Prod.ext ?_ ?_)
    · exact congrArg (fun z : Fin t × (Fin r → ↥J) ↦ z.1) hxy
    exact funext fun i ↦ congrArg (fun z ↦ (z.2 i).val) hxy
  have hc := Fintype.card_le_of_injective _ hf
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at hc
  have hcard : J.card = 2*n+1 := by
    rw [show J = Icc (-(n:ℤ)) n from rfl, Int.card_Icc]
    omega
  have hfloor : (n:ℝ) ≤ B := Nat.floor_le (zero_le_one.trans hb)
  have hle : (J.card:ℝ) ≤ 3*B := by
    rw [hcard]
    push_cast
    linarith
  exact (show (S.card:ℝ) ≤ (t:ℝ) * (J.card:ℝ)^r by exact_mod_cast hc).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hle r) (Nat.cast_nonneg _))

/-- A Mordell--Weil embedding on a locus. Linear control of the
coordinates by one plus the canonical height suffices here. -/
structure Lattice (U : Set A) where
  rank : ℕ
  torsion : ℕ
  tpos : 0 < torsion
  e : A → Fin torsion × (Fin rank → ℤ)
  injective : Set.InjOn e U
  height : A → ℝ
  L : ℝ
  one : 1 ≤ L
  coord : ∀ x ∈ U, ∀ i, (((e x).2 i).natAbs:ℝ) ≤ L * (1 + height x)

theorem Lattice.count (D : Lattice U) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ X : ℝ, 1 ≤ X → ∀ x ∈ U, P X x → D.height x ≤ C * (1 + Real.log X)) :
    CountBound logRate P U := by
  have ht := D.tpos
  have hL := D.one
  have hl : 0 < D.L := zero_lt_one.trans_le hL
  refine ⟨D.rank,(D.torsion:ℝ) * (3*(D.L*(1+C)))^D.rank, by positivity, ?_⟩
  intro X hX S hs
  let V := 1 + Real.log X
  have hv : 1 ≤ V := le_add_of_nonneg_right (Real.log_nonneg hX)
  have hB : 1 ≤ D.L * (1+C) * V :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hL (le_add_of_nonneg_right hC)) hv
  have hbox : ∀ x ∈ S, x ∈ U ∧ ∀ i, (((D.e x).2 i).natAbs:ℝ) ≤ D.L * (1+C) * V := by
    intro x hx
    obtain ⟨hu, hp⟩ := hs x hx
    refine ⟨hu, fun i ↦ (D.coord x hu i).trans ?_⟩
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hl.le
    rw [add_mul, one_mul]
    exact add_le_add hv (h X hX x hu hp)
  have hc := integer_box D.e D.injective S hB hbox
  rw [← mul_assoc 3, mul_pow, ← mul_assoc] at hc
  exact hc

/-- The parametrization of a rational component after pulling back
one projection of degree at least two. -/
structure Parametrization (U : Set A) where
  degree : ℕ
  high : 2 ≤ degree
  e : A → Fin 2 → ℤ
  injective : Set.InjOn e U
  height : A → ℝ
  one : ∀ x ∈ U, 1 ≤ height x
  coord : ∀ x ∈ U, ∀ i, ((e x i).natAbs:ℝ) ≤ height x

theorem Parametrization.count (D : Parametrization U) {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ X : ℝ, 1 ≤ X → ∀ x ∈ U, P X x → D.height x ^ D.degree ≤ C*X) :
    CountBound linearRate P U := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  refine ⟨0,9*C,by positivity,?_⟩
  intro X hX S hs
  let e : A → Fin 1 × (Fin 2 → ℤ) := fun x ↦ (0,D.e x)
  have inj : Set.InjOn e U := fun _ hx _ hy he ↦ D.injective hx hy (congrArg Prod.snd he)
  have hcx := one_le_mul_of_one_le_of_one_le hC hX
  have hb : 1 ≤ Real.sqrt (C*X) := Real.one_le_sqrt.mpr hcx
  refine (integer_box e inj S hb ?_).trans (le_of_eq ?_)
  · intro x hx
    obtain ⟨hu,hp⟩ := hs x hx
    refine ⟨hu, fun i ↦ (D.coord x hu i).trans ?_⟩
    exact Real.le_sqrt_of_sq_le ((pow_le_pow_right₀ (D.one x hu) D.high).trans (h X hX x hu hp))
  · rw [Nat.cast_one]
    change (1:ℝ)*(3*Real.sqrt (C*X))^2 = 9*C*X
    rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hcx)]
    ring

end BeyondBox.GranvilleTwists
