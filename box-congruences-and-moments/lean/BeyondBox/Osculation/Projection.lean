module

public import BeyondBox.Osculation.Field

/-!
# Each coordinate of a smooth origin with inexact excess contact
lies in a bounded-degree zero set
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Generic BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.Osculation

variable {R F : Type*} [CommRing R] [Field F] {e n : ℕ}

def Excess (P : Plane F) (d : Fin 2 → ℕ) (f : Fin 2 → F[X]) : Prop :=
  (∀ j, (f j).natDegree ≤ d j) ∧ SmoothAt P f ∧
    X^(d 0+d 1+1) ∣ MvPolynomial.aeval f P ∧ MvPolynomial.aeval f P ≠ 0

def Origins (P : Plane F) (d : Fin 2 → ℕ) (i : Fin 2) : Set (Unit → F) :=
  {x | ∃ f : Fin 2 → F[X], (f i).eval 0 = x () ∧ Excess P d f}

set_option maxHeartbeats 500000 in
theorem not_dense {A : ℕ → Type*} [∀ n, Field (A n)] (hA : Growing A)
    (P : ∀ n, Plane (A n)) (hd : ∀ n, (P n).totalDegree ≤ e)
    (d : Fin 2 → ℕ) (i : Fin 2) :
    ¬ Dense (fun n => Origins (P n) d i) := by
  let S := fun n => Origins (P n) d i
  intro hs
  obtain ⟨J,hJ,hj⟩ := (ideal S).exists_le_maximal (proper S hs)
  let L := Sections S ⧸ J
  let : Field L := Ideal.Quotient.field J
  let q : Sections S →+* L := Ideal.Quotient.mk J
  have hq (v) (h : Thin S v) : q v = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hj h)
  have : CharZero L := char_zero S hA q hq
  obtain ⟨D,hD,hu⟩ := partials (independent S q hq) (fun _ => 1)
  let B := fun z : Sites S => A z.1
  obtain ⟨p,hp⟩ := assemble_mv P hd
  let Q := p.map (const S)
  have hQ (z : Sites S) : Q.map (proj B z) = P z.1 := by
    unfold Q
    rw [MvPolynomial.map_map]
    exact hp z.1
  choose f h₀ hb hv he hn using fun z : Sites S => z.2.property
  choose g hg hgf using fun j => assemble (fun z => f z j) (fun z => hb z j)
  have hf (z : Sites S) : push (proj B z) g = f z := funext fun j => hgf j z
  have hh : (push q g i).eval 0 = (q ∘ point S) () := by
    rw [push,← coeff_zero_eq_eval_zero,coeff_map]
    apply congrArg q
    funext z
    change proj B z ((g i).coeff 0) = _
    rw [← coeff_map,hgf,coeff_zero_eq_eval_zero]
    exact h₀ z
  have hz : MvPolynomial.aeval (push q g) (Q.map q) ≠ 0 := by
    apply nonzero_limit (A := B)
    intro z
    rw [hf,hQ]
    exact hn z
  apply hz
  unfold Q
  rw [MvPolynomial.map_map]
  apply exact_contact _ _ _ d (fun j => natDegree_map_le.trans (hg j)) _ _ D
    (fun r => hD (up S q r)) (i := i)
  · change D ((push q g i).eval 0) ≠ 0
    rw [hh,hu]
    exact one_ne_zero
  · rw [← MvPolynomial.map_map]
    apply smooth_limit (A := B)
    intro z
    rw [hf,hQ]
    exact hv z
  rw [← MvPolynomial.map_map]
  apply contact_limit (A := B)
  intro z
  rw [hf,hQ]
  exact he z

universe v

theorem threshold (e : ℕ) (d : Fin 2 → ℕ) (i : Fin 2) :
    ∃ b : ℕ, ∀ (L : Type v) [Field L], (∀ m : ℕ, 0 < m → m ≤ b → (m : L) ≠ 0) →
      ∀ P : Plane L, P.totalDegree ≤ e →
      ∃ H : MvPolynomial Unit L, H ≠ 0 ∧ H.totalDegree ≤ b ∧
        ∀ u ∈ Origins P d i, MvPolynomial.eval u H = 0 := by
  by_contra! he
  choose A a hA P hd hp using he
  let : ∀ n, Field (A n) := a
  exact not_dense hA P hd d i hp

end BeyondBox.Osculation
