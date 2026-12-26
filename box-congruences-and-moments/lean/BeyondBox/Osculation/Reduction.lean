module

public import BeyondBox.Osculation.Reduced

/-!
# An excessive contact from the polynomial normalization
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Generic
open scoped Classical

namespace BeyondBox.Osculation

variable {F : Type} [Field F] {D : Scale F} {K : ℕ}
  {γ : Fin 2 → ℝ} {u : Fin 2 → F[X]} {t : F} {β : ℝ}

namespace Frame

variable (A : Frame D u)

variable (P : Plane D.ring)

theorem read (n : ℕ) :
    D.ring.subtype ((MvPolynomial.aeval A.f P).coeff n) =
    (MvPolynomial.aeval u (P.map D.ring.subtype)).coeff n * A.t ^ n := by
  let T := C A.t * X
  have hc : (algebraMap F F[X]).comp (RingHom.id F) =
      (compRingHom T).comp (algebraMap F F[X]) :=
    RingHom.ext fun _ => C_comp.symm
  have he := MvPolynomial.map_aeval_eq_aeval_map _ _ hc (P.map D.ring.subtype) u
  rw [MvPolynomial.map_id] at he
  have hh : push D.ring.subtype A.f = fun i => compRingHom T (u i) := funext A.image
  rw [← coeff_map,map_subst,hh,← he]
  exact comp_C_mul_X_coeff

theorem contact (hb : Bounded D u γ) (hγ : ∀ i, 0 ≤ γ i) (hg : γ 0+γ 1 < 1)
    (h : ∀ n, D.high ((MvPolynomial.aeval u (P.map D.ring.subtype)).coeff n) 1) :
    X^(A.deg 0+A.deg 1+1) ∣ MvPolynomial.aeval A.pair (P.map D.red) := by
  rw [X_pow_dvd_iff]
  intro n hn
  have hc : (n:ℝ) ≤ (A.deg 0:ℝ) + A.deg 1 := by exact_mod_cast Nat.le_of_lt_succ hn
  have hl := mul_le_mul_of_nonneg_right hc A.rate
  rw [add_mul] at hl
  have hp : 0 < 1+n*(-A.β) := by linarith [A.price hb hγ 0,A.price hb hγ 1]
  rw [pair,← map_subst,coeff_map]
  apply D.vanishes _ _ hp
  change D.high (D.ring.subtype _) _
  rw [A.read P]
  exact D.mul (h n) (A.exact.pow n).high

end Frame

theorem recover [IsAlgClosed F] (P : Plane D.ring) (z : Fin 2 → D.ring)
    (hd : ∀ i, (u i).natDegree ≤ K) (hn : ¬∀ i, (u i).natDegree = 0)
    (h₀ : ∀ i, (u i).eval 0 = z i)
    (hb : Bounded D u γ) (hγ : ∀ i, 0 ≤ γ i) (hg : γ 0+γ 1 < 1)
    (h : ∀ n, D.high ((MvPolynomial.aeval u (P.map D.ring.subtype)).coeff n) 1) :
    ∃ d : Fin 2 → ℕ, (∀ i, d i ≤ K) ∧ Exceptional (P.map D.red) (D.red ∘ z) d := by
  obtain ⟨A⟩ := frame hb hd hn
  exact ⟨A.deg,A.degree hd,A.pair,A.start z h₀,⟨fun _ => le_rfl,
    A.contact P hb hγ hg h⟩,A.moves⟩

end BeyondBox.Osculation
