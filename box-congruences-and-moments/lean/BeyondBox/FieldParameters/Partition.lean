module

public import BeyondBox.FieldParameters.Haar

/-!
# Finite precision partitions of the primitive local domains
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open Filter MeasureTheory

/-- The common level n may represent different actual precisions at
different primes. Every chosen residual class has a representative. -/
structure Partition (Y X : Type*) [MeasurableSpace Y] where
  cell : ℕ → Finset X
  read : ℕ → Y → X
  center : ℕ → X → Y
  forget : ℕ → X → X
  mem : ∀ n y, read n y ∈ cell n
  read_center : ∀ n x, x ∈ cell n → read n (center n x) = x
  coherent : ∀ n y, forget n (read (n+1) y) = read n y
  measured : ∀ n x, x ∈ cell n → MeasurableSet {y | read n y = x}

namespace Partition
variable {Y X : Type*} [MeasurableSpace Y] (U : Partition Y X)
    (μ : Measure Y) [IsFiniteMeasure μ]

def wt (n : ℕ) (x : X) : ℝ := μ.real {y | U.read n y = x}

theorem filtered (n : ℕ) (P : X → Prop) [DecidablePred P] :
    (∑ x ∈ U.cell n with P x, U.wt μ n x) = μ.real {y | P (U.read n y)} := by
  have he : {y | P (U.read n y)} =
      ⋃ x ∈ (U.cell n).filter P, {y | U.read n y = x} := by
    ext y
    simp [U.mem]
  rw [he]
  symm
  refine measureReal_biUnion_finset ?_ (fun x hx ↦ U.measured n x (mem_filter.mp hx).1)
  intro a _ b _ hab
  exact Set.disjoint_left.mpr fun _ ha hb ↦ hab (Eq.trans (Eq.symm ha) hb)

theorem total (n : ℕ) : (∑ x ∈ U.cell n, U.wt μ n x) = μ.real Set.univ := by
  simpa using U.filtered μ n (fun _ ↦ True)

theorem split_weight (n : ℕ) (x : X) : U.wt μ n x =
    ∑ y ∈ U.cell (n+1) with U.forget n y = x, U.wt μ (n+1) y := by
  rw [U.filtered]
  simp only [U.coherent, wt]

theorem parent (n : ℕ) (x : X) (hx : x ∈ U.cell (n+1)) : U.forget n x ∈ U.cell n := by
  have h := U.mem n (U.center (n+1) x)
  rwa [← U.coherent, U.read_center (n+1) x hx] at h

end Partition

/-- Local pointwise specialization data on the unbranched open. The exponent
k records excess valuation. The terminal cell at resolution n includes all
points of excess at least n. The error constants are fixed at each prime. -/
structure Place {Y : Type*} [MeasurableSpace Y] (X : Type*) (μ : Measure Y)
    (p : Nat.Primes) (m B b : ℕ) (C : ℝ) where
  cells : Partition Y X
  k : Y → ℕ
  v : Y → ℕ
  d : Y → ℕ
  low : ℝ
  high : ℝ
  low_pos : 0 < low
  low_le : low ≤ 1
  high_one : 1 ≤ high
  good : ¬ p.val ∣ b → low = 1 ∧ high = 1
  lower : ∀ y, low ≤ localWeight B p (v y) (d y)
  upper : ∀ y, localWeight B p (v y) (d y) ≤
    high * ((p.val ^ k y : ℕ) : ℝ) ^ (2 * (m : ℝ) / B)
  total : μ.real Set.univ = primitiveMass p
  tail : ∀ i : ℕ, μ.real {y | i+1 ≤ k y} ≤ C * (p.val:ℝ) ^ (-(↑(i+2) : ℝ))
  precision : ∀ n y z, cells.read n y = cells.read n z →
    min n (k y) = min n (k z) ∧ (k y < n → localWeight B p (v y) (d y) = localWeight B p (v z) (d z))

namespace Place
variable {Y X : Type*} [MeasurableSpace Y] {μ : Measure Y} {m B b : ℕ} {C : ℝ} {p : Nat.Primes}
    (A : Place X μ p m B b C)

def depth (n : ℕ) (x : X) := min n (A.k (A.cells.center n x))

def weight (n : ℕ) (x : X) : ℝ :=
  let y := A.cells.center n x
  if A.k y < n then localWeight B p (A.v y) (A.d y) else A.low

theorem read_depth (n : ℕ) (y : Y) : A.depth n (A.cells.read n y) = min n (A.k y) :=
  (A.precision n _ _ (A.cells.read_center n _ (A.cells.mem n y))).1

theorem read_weight (n : ℕ) (y : Y) :
    A.weight n (A.cells.read n y) = if A.k y < n then localWeight B p (A.v y) (A.d y) else A.low := by
  obtain ⟨he, hw⟩ := A.precision n _ _ (A.cells.read_center n _ (A.cells.mem n y))
  unfold weight
  dsimp only
  split
  · rename_i hk
    rw [ite_eq_left (show A.k y < n by omega)]
    exact hw hk
  · rw [ite_eq_right (show ¬A.k y < n by omega)]

theorem positive (n : ℕ) (x : X) : 0 < A.weight n x := by
  unfold weight
  dsimp only
  split
  · exact A.low_pos.trans_le (A.lower _)
  · exact A.low_pos

theorem weight_bounds (n : ℕ) (x : X) : A.low ≤ A.weight n x ∧
    A.weight n x ≤ A.high * ((p.val ^ A.depth n x : ℕ) : ℝ) ^ (2 * (m : ℝ) / B) := by
  unfold weight depth
  dsimp only
  split
  · rename_i hk
    rw [min_eq_right hk.le]
    exact ⟨A.lower _, A.upper _⟩
  · refine ⟨le_rfl, A.low_le.trans <| one_le_mul_of_one_le_of_one_le A.high_one ?_⟩
    exact Real.one_le_rpow (by exact_mod_cast one_le_pow₀ p.property.pos) (by positivity)

theorem increasing (n : ℕ) (x : X) (hx : x ∈ A.cells.cell (n+1)) :
    A.depth n (A.cells.forget n x) ≤ A.depth (n+1) x ∧
    A.weight n (A.cells.forget n x) ≤ A.weight (n+1) x := by
  set y := A.cells.center (n+1) x
  have he := A.cells.read_center (n+1) x hx
  change A.cells.read (n+1) y = x at he
  rw [← he, A.cells.coherent, A.read_depth, A.read_depth, A.read_weight, A.read_weight]
  refine ⟨by omega, ?_⟩
  split_ifs with h h' h'
  · exact le_rfl
  · omega
  · exact A.lower _
  · exact le_rfl

end Place

end BeyondBox.FieldParameters
