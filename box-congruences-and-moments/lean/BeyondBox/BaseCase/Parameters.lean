module

public import BeyondBox.BaseCase.Expanded

/-!
# One shared tuple of coefficients for all digit sites

Measurements and offsets may have arbitrary dependence within a block.
The free lifts have one slot per matrix entry, one per offset, and the
square list of polynomial coefficients from the Box library.
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments BeyondBox.Sparse BeyondBox.Height
open scoped Classical

namespace BeyondBox.BaseCase

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (W j)]
  {Λ : Finset (J → ℕ)} {θ : J → ℝ} {F : Family W} {K N d r : ℕ} {α δ σ C : ℝ}
  {p : ℕ} [Fact p.Prime]

namespace Layout

variable (L : Layout ι W Λ)

abbrev Slots (D : J → Type*) := (Σ i, D (L.b i)) ⊕ ι ⊕ Systems.Entries L.Γ

def record (a : Maps D W p) (s : Values W p) (c : Systems.Entries L.Γ → ZMod p) :
    L.Slots D → ZMod p :=
  Sum.elim (fun u => a (L.b u.1) (Pi.single u.2 1) (L.row u.1)) (Sum.elim (L.read s) c)

def matrix (q : L.Slots D → ℤ) (x : Digits D) (i : ι) :=
  (∑ j, x (L.b i) j * q (.inl ⟨i,j⟩)) + q (.inr (.inl i))

def coeff (q : L.Slots D → ℤ) (e : Systems.Entries L.Γ) := q (.inr (.inr e))

omit [Fintype J] [∀ j, Fintype (W j)] in
theorem lifted (a : Maps D W p) (s : Values W p) {q : L.Slots D → ℤ}
    {c : Systems.Entries L.Γ → ZMod p} (hq : ∀ j, (q j : ZMod p) = L.record a s c j)
    (x : Digits D) (i : ι) :
    (L.matrix q x i : ZMod p) = L.read (observe a s x) i := by
  let v := x (L.b i)
  have h : ∑ j, v j • (Pi.single j (1:ℤ) : D (L.b i) → ℤ) = v := by
    simp_rw [← Pi.single_zsmul,zsmul_eq_mul,mul_one]
    exact univ_sum_single v
  have he := congrArg (fun u => a (L.b i) u (L.row i)) h
  simp only [map_sum,Finset.sum_apply,map_zsmul] at he
  simp only [Pi.smul_apply,zsmul_eq_mul] at he
  simp only [matrix,Int.cast_add,Int.cast_sum,Int.cast_mul,hq,record,Sum.elim_inl,Sum.elim_inr]
  exact congrArg (· + L.read s i) he

def Valid (K p : ℕ) (q : L.Slots D → ℤ) (x : Digits D) : Prop :=
  (∀ j, (p:ℤ) ∣ Systems.evaluate L.Γ (L.coeff q) j (L.matrix q x)) ∧
    ∃ B ∈ Witness.tests L.Γ K, ¬ p ∣ (Witness.specialize (L.coeff q) (L.matrix q x) B).natAbs

end Layout

end BeyondBox.BaseCase
