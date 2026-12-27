module

public import BeyondBox.SparseSieve.LinearSieve
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.LinearCombination

/-!
# The primitive two-dimensional grid of approximants
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

abbrev Point := ℕ × ℕ

def side (T : ℝ) : Finset ℕ := Ioc ⌊T⌋₊ ⌊2*T⌋₊

def grid (T : ℝ) : Finset Point := side T ×ˢ side T

def form (q₀ q₁ : ℕ) (x : Point) := x.1*q₀ + x.2*q₁

def numer (a₀ a₁ : ℤ) (x : Point) : ℤ := x.1*a₀ + x.2*a₁

def admissible (q₀ q₁ : ℕ) (z : ℝ) (x : Point) : Prop :=
  x.1.Coprime x.2 ∧ (form q₀ q₁ x).Coprime (q₀*q₁) ∧ Squarefree (form q₀ q₁ x) ∧
    (form q₀ q₁ x).primeFactors.card ≤ 3 ∧ rough z (form q₀ q₁ x)

def family (q₀ q₁ : ℕ) (T z : ℝ) := (grid T).filter (admissible q₀ q₁ z)

variable {T : ℝ} {m n q₀ q₁ : ℕ} {x y : Point}

theorem mem_side (hT : 0 ≤ T) :
    n ∈ side T ↔ T < n ∧ (n:ℝ) ≤ 2*T := by
  rw [side,mem_Ioc,Nat.floor_lt hT,Nat.le_floor_iff (by positivity)]

theorem mem_grid (hT : 0 ≤ T) :
    x ∈ grid T ↔ (T < x.1 ∧ (x.1:ℝ) ≤ 2*T) ∧ (T < x.2 ∧ (x.2:ℝ) ≤ 2*T) := by
  rw [grid,mem_product,mem_side hT,mem_side hT]

theorem grid_pos (hT : 0 ≤ T) (hx : x ∈ grid T) : 0 < x.1 ∧ 0 < x.2 :=
  ⟨Nat.cast_pos.mp (lt_of_le_of_lt hT ((mem_grid hT).mp hx).1.1),
    Nat.cast_pos.mp (lt_of_le_of_lt hT ((mem_grid hT).mp hx).2.1)⟩

theorem form_pos (hT : 0 ≤ T) (hx : x ∈ grid T) (hq : 0 < q₀) :
    0 < form q₀ q₁ x :=
  lt_of_lt_of_le (Nat.mul_pos (grid_pos hT hx).1 hq) (Nat.le_add_right _ _)

theorem form_inj (hT : 0 ≤ T) (hq : q₀.Coprime q₁) (hbig : 2*T < (q₀:ℝ)) :
    Set.InjOn (form q₀ q₁) (grid T : Set Point) := by
  intro x hx y hy he
  have hq₀ : 0 < q₀ := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity : 0 ≤ 2*T) hbig)
  have hm (w : Point) : form q₀ q₁ w ≡ w.2*q₁ [MOD q₀] := by
    simp [Nat.ModEq,form,Nat.add_mod]
  have h₁ : x.2 * q₁ ≡ y.2 * q₁ [MOD q₀] := by
    exact (hm x).symm.trans (by rw [he]; exact hm y)
  have h₂ : x.2 ≡ y.2 [MOD q₀] := Nat.ModEq.cancel_right_of_coprime hq h₁
  have hu (w) (hw : w ∈ grid T) : w.2 < q₀ :=
    Nat.cast_lt.mp (((mem_grid hT).mp hw).2.2.trans_lt hbig)
  have h₃ := h₂.eq_of_lt_of_lt (hu x hx) (hu y hy)
  rw [form,form,h₃] at he
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hq₀ (Nat.add_right_cancel he)) h₃

theorem distinct_family (hT : 0 ≤ T) (hq : q₀.Coprime q₁) (hbig : 2*T < (q₀:ℝ))
    (z : ℝ) :
    ((family q₀ q₁ T z).image (form q₀ q₁)).card = (family q₀ q₁ T z).card :=
  card_image_of_injOn ((form_inj hT hq hbig).mono (filter_subset _ _))

def det (q₀ q₁ : ℕ) (a₀ a₁ : ℤ) : ℤ := a₁*q₀ - a₀*q₁

variable {a₀ a₁ : ℤ}

theorem det_coprime (hd : det q₀ q₁ a₀ a₁ ^ 2 = 1) : q₀.Coprime q₁ := by
  refine Nat.isCoprime_iff_coprime.mp ⟨det q₀ q₁ a₀ a₁ * a₁, -det q₀ q₁ a₀ a₁ * a₀, ?_⟩
  unfold det at *
  linear_combination hd

theorem numer_coprime (hd : det q₀ q₁ a₀ a₁ ^ 2 = 1) (hx : x.1.Coprime x.2) :
    IsCoprime (numer a₀ a₁ x) (form q₀ q₁ x : ℤ) := by
  obtain ⟨u,v,h⟩ := hx.isCoprime
  refine ⟨det q₀ q₁ a₀ a₁ * (v*q₀-u*q₁), det q₀ q₁ a₀ a₁ * (u*a₁-v*a₀), ?_⟩
  rw [numer,form]
  push_cast
  unfold det at *
  linear_combination (u*x.1+v*x.2) * hd + h

/-- The right side of the inverse formula can use any inverse representative
of the signed multiplier times the second coordinate. -/
theorem inverse_formula (hd : det q₀ q₁ a₀ a₁ ^ 2 = 1) {b j : ℤ}
    (hb : j * x.2 * b ≡ 1 [ZMOD form q₀ q₁ x]) :
    j * numer a₀ a₁ x * (det q₀ q₁ a₀ a₁ * q₀ * b) ≡ 1 [ZMOD form q₀ q₁ x] := by
  refine Int.ModEq.trans ?_ hb
  rw [Int.modEq_iff_dvd]
  refine ⟨-j * b * det q₀ q₁ a₀ a₁ * a₀, ?_⟩
  rw [numer,form]
  push_cast
  unfold det at *
  linear_combination -j*b*x.2 * hd

end BeyondBox.SparseSieve
