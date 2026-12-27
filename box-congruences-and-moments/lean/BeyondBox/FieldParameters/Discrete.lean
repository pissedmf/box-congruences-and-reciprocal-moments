module

public import BeyondBox.FieldParameters.Digital
public import BeyondBox.FieldParameters.CRT
public import BeyondBox.FieldParameters.Weights
public import BeyondBox.FieldParameters.Moduli
public import BeyondBox.FieldParameters.LocalChart

/-!
# Exact formation of classes from single-prime residue data
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open Filter MeasureTheory

namespace Residue

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {p : Nat.Primes} {m b : ℕ}
    {C : ℝ} (A : Residue μ p m b C)

def asPlace (B : ℕ) : Place Code μ p m B b C where
  cells := A.cells
  k := A.k
  v := A.v
  d := A.d
  low := A.low B
  high := high m B b p
  low_pos := A.low_pos B
  low_le := A.low_le B
  high_one := high_one _ _ _ _
  good := A.good B
  lower := A.lower B
  upper := A.upper B
  total := A.total
  tail := by
    intro i
    have h : {y | i+1 ≤ A.k y} = {y | i+2 ≤ A.h y} := by
      ext y
      simp only [Set.mem_ofPred_eq, k]
      omega
    rw [h]
    exact A.tail i
  precision := by
    intro n y z h
    obtain ⟨he, hv⟩ := A.finite_precision n y z h
    refine ⟨he, fun h' ↦ ?_⟩
    rw [(hv h').1, (hv h').2]

end Residue

namespace Discrete

variable {Y : Nat.Primes → Type*} [∀ p, MeasurableSpace (Y p)] {μ : ∀ p, Measure (Y p)}
    {m b k d : ℕ} {C : ℝ} (A : ∀ p, Residue (μ p) p m b C)

def family (B : ℕ) (hc : 0 ≤ C) : Family Residue.Code μ m B b :=
  ⟨C, hc, fun p ↦ (A p).asPlace B⟩

variable {ν : Type*} (box : Finset ν) (u v : ν → ℤ)

def table (k d : ℕ) : Register ν Residue.Code where
  Z := Modulus.sieve b k d
  H := predicates A k d
  box := box
  vector := fun w ↦ (Modulus.sieve b k d).read (u w) (v w)
  row := fun p ↦ (A p.val).row ((Modulus.sieve b k d).q.factorization p.val.val)

def localChart (B : ℕ) (hc : 0 ≤ C) (hb : 0 < b) (ha : Adequate b) (hk : 0 < k) (hd : 0 < d) :
    LocalChart (family A B hc) (table A box u v k d) k d where
  digit := fun p ↦ (A p.val).key ((Modulus.sieve b k d).q.factorization p.val.val)
  reads := by
    have h : ∀ᶠ n : ℕ in atTop, ∀ p : (Modulus.sieve b k d).U,
        (Modulus.sieve b k d).q.factorization p.val.val ≤ n :=
      eventually_all.mpr fun _ ↦ eventually_ge_atTop _
    filter_upwards [h] with n hn p y
    exact (A p.val).row_reads (hn p) y
  prim := fun p y ↦ (A p.val).prim _ (Modulus.depth_pos p) y
  mass := fun p z h ↦ (A p.val).mass _ (Modulus.depth_pos p) z h
  exactAt := fun p hp y ↦ (A p.val).exact_iff (Modulus.selected hb ha hk hd p.val hp) y
  deep := by
    intro p hp y
    refine ((A p.val).deep_iff (Modulus.auxiliary hb hk hd p.val hp) y).trans ?_
    change 2 ≤ (A p.val).h y ↔ 1 ≤ (A p.val).h y - 1
    omega
  charge := by
    intro p hp y hy
    have he := (A p.val).charge_eq (Modulus.selected hb ha hk hd p.val hp) y hy
    exact ((A p.val).ratio_power B y).trans (congrArg (fun c : ℝ ↦ c ^ (2 / (B:ℝ))) he.symm)

end Discrete

end BeyondBox.FieldParameters
