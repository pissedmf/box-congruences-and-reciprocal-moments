module

public import BeyondBox.Generic.Specialize
public import BeyondBox.Generic.Independence

/-!
# Critical projected origins cannot be Zariski dense with growing complexity

The coefficient equations can vary with the field as long as their
degrees stay bounded. Neither irreducibility nor smoothness is needed.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Generic

variable {ι σ η : Type*} [Fintype ι] [Fintype σ] [Fintype η]
  {F : ℕ → Type*} [∀ n, Field (F n)] {L : Type*} [Field L]

/-- Project the starting points at which the differential on the path
coefficient scheme fails to be onto. -/
def Critical (P : σ → MvPolynomial ι L) (π : η → ι) (a : ℕ) : Set (η → L) :=
  {u | ∃ f : ι → L[X], (∀ i, (f i).natDegree ≤ a) ∧
    (∀ s, MvPolynomial.aeval f (P s) = 0) ∧ (∀ j, (f (π j)).eval 0 = u j) ∧
      ¬ Lift P f π a}

set_option maxHeartbeats 700000 in
theorem critical_not_dense (hF : Growing F) (P : ∀ n, σ → MvPolynomial ι (F n))
    (d : σ → ℕ) (hd : ∀ n s, (P n s).totalDegree ≤ d s) (π : η → ι) (a : ℕ) :
    ¬ Dense (fun n => Critical (P n) π a) := by
  let S := fun n => Critical (P n) π a
  intro hs
  obtain ⟨J,hJ,hj⟩ := (ideal S).exists_le_maximal (proper S hs)
  let L := Sections S ⧸ J
  let : Field L := Ideal.Quotient.field J
  let q : Sections S →+* L := Ideal.Quotient.mk J
  have hq (v) (h : Thin S v) : q v = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hj h)
  have : CharZero L := char_zero S hF q hq
  have hi := independent S q hq
  choose D hD hD' using fun j : η =>
    Jacobian.partials hi (fun i => if i = j then 1 else 0)
  let A := fun z : Sites S => F z.1
  choose p hp using fun s => assemble_mv (fun n => P n s) (fun n => hd n s)
  let Q := fun s => (p s).map (const S)
  have hQ (s) (z : Sites S) : (Q s).map (proj A z) = P z.1 s := by
    unfold Q
    rw [MvPolynomial.map_map]
    exact hp s z.1
  choose f hb he hu hn using fun z : Sites S => z.2.property
  choose g hg hgf using fun i => assemble (fun z => f z i) (fun z => hb z i)
  have hgf' (z : Sites S) : push (proj A z) g = f z := funext fun i => hgf i z
  have hid (s) : MvPolynomial.aeval g (Q s) = 0 := by
    apply separate (F := A)
    intro z
    rw [map_subst,hQ,hgf',Polynomial.map_zero]
    exact he z s
  have heval (i) : (push q g (π i)).eval 0 = (q ∘ point S) i := by
    rw [push,← coeff_zero_eq_eval_zero,coeff_map]
    apply congrArg q
    funext z
    change proj A z ((g (π i)).coeff 0) = _
    rw [← coeff_map,hgf,coeff_zero_eq_eval_zero]
    exact hu z i
  have hl : Lift (fun s => (Q s).map q) (push q g) π a := by
    have hh : (fun s => (Q s).map q) = (fun s => (p s).map (q.comp (const S))) :=
      funext fun s => MvPolynomial.map_map _ _ _
    rw [hh]
    apply derivation_lift _ _ _ _ (fun i => natDegree_map_le.trans (hg i)) _ D
    · exact fun j r => hD j (up S q r)
    · intro j i
      exact (congrArg (D j) (heval i)).trans (hD' j i)
    · intro s
      rw [← MvPolynomial.map_map]
      exact (map_subst q (Q s) g).symm.trans (by rw [hid,Polynomial.map_zero])
  obtain ⟨z,hz⟩ := specialize_lift q (Ideal.Quotient.mk_surjective) Q g π hl
  change Lift (fun s => (Q s).map (proj A z)) (push (proj A z) g) π a at hz
  simp only [hgf',hQ] at hz
  exact hn z hz

end BeyondBox.Generic
