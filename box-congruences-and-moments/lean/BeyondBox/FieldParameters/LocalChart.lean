module

public import BeyondBox.FieldParameters.Family
public import BeyondBox.FieldParameters.Register

/-!
# Reading the finite tests on refining local cells
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open Filter MeasureTheory

variable {X τ ν : Type*} {Y : Nat.Primes → Type*} [∀ p, MeasurableSpace (Y p)]
    {μ : ∀ p, Measure (Y p)} {m B b k d : ℕ} {E : Register ν X} {U : Family X μ m B b}

/-- These are statements for the actual local points. Resolving the cells
to a fixed finite precision suffices to read any fixed residual class.
No depth estimate involving a growing modulus is required. -/
structure LocalChart (U : Family X μ m B b) (E : Register ν X) (k d : ℕ) where
  digit : ∀ p : E.Z.U, Y p.val → E.Z.Pair p.val
  reads : ∀ᶠ n : ℕ in atTop, ∀ (p : E.Z.U) (y : Y p.val),
    E.row p n ((U.place p.val).cells.read n y) = digit p y
  prim : ∀ p y, E.H.primitive p (digit p y)
  mass : ∀ p z, E.H.primitive p z → (μ p.val).real {y | digit p y = z} =
    1 / (E.Z.size p.val : ℝ) ^ 2
  exactAt : ∀ p : E.Z.U, p.val.val ∣ b*k → ∀ y,
    E.H.exactAt p (digit p y) ↔ (U.place p.val).k y = k.factorization p.val.val
  deep : ∀ p : E.Z.U, p.val.val ∣ d → ∀ y,
    E.H.deep p (digit p y) ↔ 1 ≤ (U.place p.val).k y
  charge : ∀ p : E.Z.U, p.val.val ∣ b*k → ∀ y, E.H.exactAt p (digit p y) →
    localWeight B p.val ((U.place p.val).v y) ((U.place p.val).d y) =
      E.H.charge p (digit p y) ^ (2 / (B:ℝ))

namespace LocalChart

variable [∀ p, IsFiniteMeasure (μ p)] (L : LocalChart U E k d)

include L in
theorem eventually_prime (A : Parameters τ ν) (ha : A.bad = b) (hB : A.degree = B) :
    ∀ᶠ n : ℕ in atTop, E.Prime A U.depths n k d := by
  have ht : ∀ᶠ n : ℕ in atTop, ∀ p : E.Z.U, k.factorization p.val.val < n :=
    eventually_all.mpr fun _ ↦ eventually_gt_atTop _
  filter_upwards [L.reads, ht, eventually_ge_atTop 1] with n hn ht hn'
  have he (p : E.Z.U) (x : X) (hx : x ∈ U.rows.rows p.val n) :
      E.row p n x = L.digit p ((U.place p.val).cells.center n x) := by
    have h := hn p ((U.place p.val).cells.center n x)
    rwa [(U.place p.val).cells.read_center n x hx] at h
  constructor
  · intro p x hx
    rw [he _ _ hx]
    exact L.prim _ _
  · intro p z hz
    let R := (U.place p.val).cells
    change (∑ x ∈ R.cell n, R.wt (μ p.val) n x * (if E.row p n x = z then 1 else 0)) = _
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    rw [R.filtered]
    have hd (y) : E.row p n (R.read n y) = L.digit p y := hn p y
    simp_rw [hd]
    exact L.mass p z hz
  · intro p hp x hx
    rw [ha] at hp
    rw [he _ _ hx, L.exactAt p hp]
    change _ ↔ min n ((U.place p.val).k _) = k.factorization p.val.val
    have := ht p
    omega
  · intro p hp x hx
    rw [he _ _ hx, L.deep p hp]
    change _ ↔ 1 ≤ min n ((U.place p.val).k _)
    omega
  · intro p hp x hx hv
    rw [ha] at hp
    rw [he _ _ hx] at hv ⊢
    rw [hB]
    have hk := (L.exactAt p hp _).mp hv
    change (U.place p.val).weight n x = _
    unfold Place.weight
    dsimp only
    rw [ite_eq_left (hk.trans_lt (ht p))]
    exact L.charge p hp _ hv

end LocalChart

end BeyondBox.FieldParameters
