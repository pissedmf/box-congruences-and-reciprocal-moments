module

public import BeyondBox.Eliminant.Arc

/-!
# The ordinary resultant input, with independent parameter and form variables
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BeyondBox.Taylor
open scoped Classical

namespace BeyondBox.Eliminant

variable {F E : Type} [Field F] [Field E] {m J N : ℕ}

variable {σ κ : Type} [Fintype κ] [CharZero E]

abbrev value (P : MvPolynomial σ ℚ) (x : σ → E) :=
  MvPolynomial.eval₂Hom (Rat.castHom E) x P

/-- A rational family of forms of prescribed degrees, linear in the parameters. -/
structure Family (E σ κ : Type) [Field E] [CharZero E] (J : ℕ) (d : κ → ℕ) where
  f : (σ → E) → κ → (Fin J → E) → E
  regular : ∀ k, ∃ P : MvPolynomial (σ ⊕ Fin J) ℚ,
    ∀ x z, value P (Sum.elim x z) = f x k z
  linear : ∀ a x y k z, f (fun i => a*x i + y i) k z = a*f x k z + f y k z
  homogeneous : ∀ x k z a, f x k (fun i => a*z i) = f x k z * a^(d k)

namespace Family

variable {d : κ → ℕ} (H : Family E σ κ J d)

def free (x : σ → E) := ∀ z ≠ 0, ∃ k, H.f x k z ≠ 0

def avoids (N : ℕ) (a : Fin J → κ → E) (x : σ → E) :=
  ∀ z ≠ 0, ∃ i, ∑ k, a i k * (H.f x k z)^(N / d k) ≠ 0

/-- Standard external facts used here. Take J constant linear combinations
of the forms raised to common degree N. The projective incidence theorem
gives a choice with nonzero resultant at any basepoint-free specialization.
The ordinary resultant has degree N^(J-1) in each row. Its diagonal
variable substitution law holds for singular diagonal maps as well. -/
def Projection (E : Type) [Field E] [CharZero E] : Prop :=
  ∀ {σ κ : Type} [Fintype σ] [Fintype κ] {J N D : ℕ} {d : κ → ℕ}
    (H : Family E σ κ J d), 0 < J → 0 < N →
    (∀ k, 0 < d k ∧ d k ∣ N ∧ N / d k ≤ D) →
    ∀ x, H.free x →
    ∃ (a : Fin J → κ → E) (P : MvPolynomial σ ℚ),
      P.totalDegree ≤ J * D * N^(J-1) ∧ value P x ≠ 0 ∧
      (∀ y, value P y ≠ 0 ↔ H.avoids N a y) ∧
      ∀ (b : Fin J → E) y, (∀ k z, H.f y k z = H.f x k (fun i => b i * z i)) →
        value P y = (∏ i, b i)^(N^J) * value P x

end Family

end BeyondBox.Eliminant
