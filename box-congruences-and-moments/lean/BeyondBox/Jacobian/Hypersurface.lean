module

public import BeyondBox.Generic.Paths
public import BeyondBox.Generic.Independence

/-!
# Uniform exceptional hypersurfaces for polynomial sums

If the degrees required to contain the moving tuples were unbounded,
the quotient construction would produce a motion through an independent
tuple in characteristic zero. This bypasses positive-characteristic
separability and gives uniformity even as the polynomial varies.
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Generic
open scoped Classical

namespace BeyondBox.Jacobian

variable {ι : Type*} [Fintype ι] {F : ℕ → Type*} [∀ n, Field (F n)]

theorem not_dense (hn : 2 ≤ Fintype.card ι) (hF : Growing F)
    (P : ∀ n, Polynomial (F n)) (hd : ∀ n, (P n).natDegree = Fintype.card ι)
    (k : ℕ) : ¬ Dense (fun n => {u : ι → F n | Moves (P n) k u}) := by
  let S (n : ℕ) := {u : ι → F n | Moves (P n) k u}
  intro hdense
  obtain ⟨J,hJ,hj⟩ := (ideal S).exists_le_maximal (proper S hdense)
  let L := Sections S ⧸ J
  let : Field L := Ideal.Quotient.field J
  let q : Sections S →+* L := Ideal.Quotient.mk J
  have hq (v) (h : Thin S v) : q v = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hj h)
  have : CharZero L := char_zero S hF q hq
  have hi := independent S q hq
  obtain ⟨B,_,hB⟩ := assemble P (fun n => (hd n).le)
  let R := B.map (const S)
  have hR (x : Sites S) : R.map (proj (fun z : Sites S => F z.1) x) = P x.1 := by
    unfold R
    rw [Polynomial.map_map]
    exact hB x.1
  have hdeg : (R.map q).natDegree = Fintype.card ι :=
    degree_preserved q R fun x => (congrArg natDegree (hR x)).trans (hd x.1)
  have hc (n : ℕ) : ∃ x, algebraMap (ground S q) L x = (R.map q).coeff n := by
    unfold R
    rw [coeff_map,coeff_map]
    exact ⟨up S q (B.coeff n),rfl⟩
  refine generic hn hdeg hc hi k (moves q R (point S) ?_)
  intro x
  rw [hR]
  exact x.2.property

universe v

/-- A uniform degree and characteristic threshold. The field itself need
not be algebraically closed. Taking it to be the algebraic closure gives
the geometric statement of the manuscript. -/
theorem hypersurface (hn : 2 ≤ Fintype.card ι) (k : ℕ) :
    ∃ b : ℕ, ∀ (L : Type v) [Field L], (∀ m : ℕ, 0 < m → m ≤ b → (m : L) ≠ 0) →
      ∀ P : L[X], P.natDegree = Fintype.card ι →
      ∃ H : MvPolynomial ι L, H ≠ 0 ∧ H.totalDegree ≤ b ∧
        ∀ u, Moves P k u → MvPolynomial.eval u H = 0 := by
  by_contra! he
  choose F f hF P hd hp using he
  let : ∀ n, Field (F n) := f
  refine not_dense hn (F := F) hF P hd k ?_
  intro n Q hq hb
  exact hp n Q hq hb

end BeyondBox.Jacobian
