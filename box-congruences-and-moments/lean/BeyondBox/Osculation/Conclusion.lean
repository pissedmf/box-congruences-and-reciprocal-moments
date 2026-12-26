module

public import BeyondBox.Osculation.Tests

/-!
# The bounded exceptional set on a path-free curve

The exceptional smooth points contribute a bounded set. Any supplied
finite set of singular points can be retained separately.
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Generic BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.Osculation

variable {R F : Type} [CommRing R] [Field F] {e n : ℕ}

open BoxMoments

variable {ι : Type} {K : ℕ}

variable (P : Plane R) (z : Fin 2 → R) (d : Fin 2 → ℕ)

def PathFree (P : Plane F) : Prop :=
  ∀ f : Fin 2 → F[X], MvPolynomial.aeval f P = 0 → ∀ i, (f i).natDegree = 0

def Singular (P : Plane F) (x : Fin 2 → F) : Prop :=
  ∀ i, MvPolynomial.eval x (MvPolynomial.pderiv i P) = 0

theorem grad_eval (P : Plane F) (f : Fin 2 → F[X]) (i : Fin 2) :
    grad P f i = MvPolynomial.eval (fun j => (f j).eval 0) (MvPolynomial.pderiv i P) := by
  rw [grad,MvPolynomial.aeval_def,← coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  congr 2
  exact RingHom.ext (fun x => eval_C)

theorem path_free (e k : ℕ) :
    ∃ b : ℕ, ∀ (L : Type) [Field L], (∀ m : ℕ, 0 < m → m ≤ b → (m : L) ≠ 0) →
      ∀ P : Plane L, P.totalDegree ≤ e → PathFree P →
      ∀ T : Finset (Fin 2 → L), (∀ x, MvPolynomial.eval x P = 0 → Singular P x → x ∈ T) →
      ∃ S : Finset (Fin 2 → L), S.card ≤ b + T.card ∧
        ∀ d : Fin 2 → ℕ, (∀ j, d j ≤ k) → ∀ x, Exceptional P x d → x ∈ S := by
  obtain ⟨b,hb⟩ := bound.{0} e k
  refine ⟨b,fun L _ hL P hd hp T ht => ?_⟩
  obtain ⟨S,hs,h⟩ := hb L hL P hd
  refine ⟨S ∪ T,(card_union_le _ _).trans (Nat.add_le_add_right hs _),?_⟩
  rintro d hc x ⟨f,h₀,⟨hf,hx⟩,j,hj⟩
  obtain rfl := (funext h₀).symm
  by_cases hv : SmoothAt P f
  · exact mem_union_left _ (h d hc _ ⟨hf,hv,hx,fun hz => hj (hp f hz j)⟩)
  refine mem_union_right _ (ht _ ?_ (fun i => ?_))
  · have he := X_pow_dvd_iff.mp hx 0 (Nat.succ_pos _)
    rw [coeff_zero_eq_eval_zero,MvPolynomial.aeval_def,← coe_evalRingHom,
      MvPolynomial.eval₂_comp_left] at he
    have h₁ : (evalRingHom (0:L)).comp (algebraMap L L[X]) = RingHom.id L :=
      RingHom.ext fun _ => eval_C
    rw [h₁] at he
    exact he
  rw [← grad_eval]
  by_contra h₁
  exact hv ⟨i,h₁⟩

end BeyondBox.Osculation
