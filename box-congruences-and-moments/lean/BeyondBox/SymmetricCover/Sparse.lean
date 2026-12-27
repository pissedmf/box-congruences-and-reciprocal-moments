module

public import BeyondBox.SymmetricCover.Piece

/-!
# Finite sparse polynomials and lists of signed Euler factors
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace BeyondBox.SymmetricCover

abbrev Sparse := List (ℕ × ℤ)

namespace Sparse

def value : Sparse → ℝ → ℝ
  | [], _ => 0
  | (n, c) :: v, x => (c : ℝ) * x ^ n + value v x

def d : Sparse → ℝ → ℝ
  | [], _ => 0
  | (n, c) :: v, x => (c : ℝ) * (n * x ^ (n - 1)) + d v x

def size : Sparse → ℕ
  | [] => 0
  | (_, c) :: v => c.natAbs + size v

theorem deriv (v : Sparse) (x : ℝ) : HasDerivAt (value v) (d v x) x := by
  induction v with
  | nil => exact hasDerivAt_const x (0 : ℝ)
  | cons a v ih =>
    obtain ⟨n, c⟩ := a
    exact ((hasDerivAt_pow n x).const_mul (c : ℝ)).add ih

theorem bound {v : Sparse} {x : ℝ} {m : ℕ}
    (hv : ∀ t ∈ v, m ≤ t.1) (hx : x ∈ Icc (0 : ℝ) 1) :
    |value v x| ≤ size v * x ^ m := by
  induction v with
  | nil => simp [value, size]
  | cons a v ih =>
    obtain ⟨n, c⟩ := a
    have he : m ≤ n := hv _ (List.mem_cons_self)
    have ht := ih (fun t h => hv t (List.mem_cons_of_mem _ h))
    rw [value, size, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ht)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1 _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.1 hx.2 he) (abs_nonneg _)

theorem positive {v : Sparse} {x : ℝ} (hv : ∀ t ∈ v, 8 ≤ t.1)
    (hs : size v ≤ 50) (hx : x ∈ Icc (0 : ℝ) (1 / 5)) : 1 / 2 ≤ 1 + value v x := by
  have he := bound hv (x := x) ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hb := he.trans (mul_le_mul (show (size v : ℝ) ≤ 50 by exact_mod_cast hs)
    (pow_le_pow_left₀ hx.1 hx.2 8) (by have := hx.1; positivity) (by norm_num))
  linarith [(abs_le.mp hb).1]

end Sparse

namespace Piece

def totalCost : List Piece → ℕ
  | [] => 0
  | t :: ts => t.cost + totalCost ts

def total (f : Piece → ℝ → ℝ) : List Piece → ℝ → ℝ
  | [], _ => 0
  | t :: ts, x => f t x + total f ts x

variable {ts : List Piece} {x : ℝ}

theorem total_deriv (ht : ∀ t ∈ ts, 0 < t.j) (hx : x ∈ Icc (0 : ℝ) (1 / 5)) :
    HasDerivAt (total logTerm ts) (total d ts x) x := by
  induction ts with
  | nil => exact hasDerivAt_const x (0 : ℝ)
  | cons t ts ih =>
    exact (log_deriv (ht t List.mem_cons_self) hx).add
      (ih (fun a h => ht a (List.mem_cons_of_mem _ h)))

theorem total_zero (ht : ∀ t ∈ ts, 0 < t.j) : total logTerm ts 0 = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have he := ht t List.mem_cons_self
    rw [total, ih (fun a h => ht a (List.mem_cons_of_mem _ h))]
    simp [logTerm, argument, he.ne']

theorem total_remainder (ht : ∀ t ∈ ts, 0 < t.j) (hx : x ∈ Icc (0 : ℝ) (1 / 5)) :
    |x * total d ts x + total initial ts x| ≤ 2 * totalCost ts * x ^ 50 := by
  induction ts with
  | nil => simp [total, totalCost]
  | cons t ts ih =>
    have he := ht t List.mem_cons_self
    have hs := ih (fun a h => ht a (List.mem_cons_of_mem _ h))
    rw [total, total, totalCost, Nat.cast_add, mul_add, mul_add, add_mul,
      show x * t.d x + x * total d ts x + (t.initial x + total initial ts x) =
        (x * t.d x + t.initial x) + (x * total d ts x + total initial ts x) by ring]
    exact (abs_add_le _ _).trans (add_le_add (remainder he hx) hs)

end Piece

end BeyondBox.SymmetricCover
