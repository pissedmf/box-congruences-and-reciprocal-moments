module

public import BeyondBox.GranvilleCount.Count
public import BeyondBox.GranvilleCount.Euler
public import BeyondBox.RadicalBound.Tail

/-!
# Canonical argument counts, positivity and the discriminant split
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.GranvilleCount

open BeyondBox.GranvilleTwists

/-- A family indexed by arguments giving nonzero values. -/
structure Family (X : Type*) (n j : ℕ) where
  F : X → ℤ
  H : X → ℝ
  growth : RadicalBound.Growth H (fun x ↦ (F x).natAbs) n
  radial : RadicalBound.Density H (fun x ↦ (F x).natAbs) n j
  pointwise : RadicalBound.Pointwise H (fun x ↦ (F x).natAbs) n j
  pos : 0 < j
  dimension : j ≤ 2
  gap : 2*j < n

variable {X : Type*} {n j : ℕ} {vol : ℝ → ℕ → ℝ} {ρ : ℕ → ℕ → ℝ}
    {V e B : ℝ} {A : ℕ → ℕ → ℝ}

namespace Family

variable (f : Family X n j)

def boxAt := f.radial.heightBox f.growth

def arguments (a : Part) := f.radial.kernelBox f.pointwise f.growth
  (fun x ↦ natAbs_decomp (f.F x)) f.pos f.gap (fun x ↦ a.accept (kernel (f.F x)))

theorem boxAt_full : fullHeight f.boxAt f.H :=
  f.radial.mem_heightBox f.growth

theorem arguments_full (a : Part) : fullKernel (f.arguments a) a f.F n :=
  f.radial.mem_kernelBox f.pointwise f.growth
    (fun x ↦ natAbs_decomp (f.F x)) f.pos f.gap (fun x ↦ a.accept (kernel (f.F x)))

def congruences (a : Part) (e : ℝ) := congruenceCount a f.F n f.boxAt e

def S (a : Part) := counted (f.arguments a)

theorem asymptotic (a : Part) (he : 0 < e)
    (hc : Progress j (f.congruences a e) vol ρ)
    (hv : VolumeEstimate j (exponent j n) V vol) (hρ : Density ρ) :
    PowerSaving j (f.S a) (V/e * series (exponent j n) ρ) :=
  argument_count f.pos f.dimension f.gap f.growth f.radial f.pointwise
    f.boxAt_full (f.arguments_full a) he hc hv hρ

include f in
theorem positive (hV : 0 < V) (he : 0 < e)
    (hA : LocalLaw A) (hB : 0 < B) (hb : HasProd (fun p : Nat.Primes ↦ A p 0) B) :
    0 < V/e * series (exponent j n) (law A B) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt f.gap
  exact mul_pos (div_pos hV he) (hA.series_pos (by unfold exponent; positivity)
    ((div_lt_one hn).mpr (by exact_mod_cast f.gap)) hB hb)

theorem partition :
    ∀ᶠ T in atTop, f.S .all T = f.S .one T + f.S .other T := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  let U := f.arguments .all T
  let P := fun x ↦ Part.accept .one (kernel (f.F x))
  have h₁ : f.arguments .one T = U.filter P := by
    ext x
    rw [f.arguments_full .one T hT, mem_filter, f.arguments_full .all T hT]
    simp only [Part.accept, P, and_true]
  have h₂ : f.arguments .other T = U.filter (fun x ↦ ¬P x) := by
    ext x
    rw [f.arguments_full .other T hT, mem_filter, f.arguments_full .all T hT]
    simp only [Part.accept, P, and_true]
  unfold S counted
  rw [h₁, h₂, ← Nat.cast_add, card_filter_add_card_filter_not]

/-- The split constants are nonnegative separately, and their sum recovers
the unrestricted coefficient. -/
theorem split {c d b : ℝ} (h : PowerSaving j (f.S .all) c)
    (h₁ : PowerSaving j (f.S .one) d) (h₂ : PowerSaving j (f.S .other) b) :
    0 ≤ d ∧ 0 ≤ b ∧ c = d+b := by
  refine ⟨h₁.nonneg ?_, h₂.nonneg ?_, h.split h₁ h₂ f.partition⟩ <;>
    exact Eventually.of_forall (fun _ ↦ Nat.cast_nonneg _)

end Family

end BeyondBox.GranvilleCount
