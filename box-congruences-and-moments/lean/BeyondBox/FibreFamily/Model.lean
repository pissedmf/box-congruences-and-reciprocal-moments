module

public import BeyondBox.FibreFamily.FormalTests
public import BeyondBox.FibreFamily.Minimum
public import BeyondBox.FibreFamily.Sharp
public import BeyondBox.FibreFamily.Orient

/-!
# The local rank estimate for pole-cleared formal series at a completed divisor
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K k L : Type} [Field K] [Field k] [Field L] {D : Scale K} {A : Subfield K}
  {z r : K} {m b d n ℓ N : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m} {δ : ℝ}

namespace Formal

variable (T : Formal R γ d b k)

theorem constants : D.Constants T.embed := ⟨fun x => (T.constant x).high⟩

def imageDimension : ℕ :=
  letI := T.constants.reduce.toAlgebra
  T.raw.contact.projected k

def profile :=
  letI := T.embed.toAlgebra
  letI := T.constants.reduce.toAlgebra
  Projection.profile k r D T.raw.contact.table (T.raw.contact.dimension k) (d^(4*m+2))

def dense : Prop :=
  letI := T.embed.toAlgebra
  DenseAt D A (Projection.table k r D T.raw.contact.table)

def special (hp : T.profile) (hd : T.dense) : Special T.raw.contact where
  k := k
  coeff := T.embed.toAlgebra
  residue := T.constants.reduce.toAlgebra
  constants := T.constants
  compatible := rfl
  ground a := (T.constant a).ground
  profile := hp
  completion := hd

theorem orientation (hp : T.profile) (hd : T.dense)
    (hN : 8 ≤ δ*N) (hi : δ*m < T.imageDimension) :
    Nonempty (Branch (T.raw.contact.motion 0) d N) ∨
      Nonempty (Branch (T.raw.swap.contact.motion 0) d N) :=
  T.raw.orientation (T.special hp hd) hN hi

theorem independent [CharP K ℓ] (H : Completed D A L)
    (hf : letI := (aeval z : Polynomial A →ₐ[A] K).toRingHom.toAlgebra
          IsFractionRing (Polynomial A) K)
    (hg : ∀ p : Polynomial A, ∀ t : ℝ, D.high (aeval z p) t ↔ ∀ i, D.high (p.coeff i) t)
    (hp : T.profile) (hd : T.dense) (hd' : 0 < d) (hℓ : ℓ.Prime)
    (hn : 0 < N) (hm : 3*N ≤ m) (hN : 8 ≤ δ*N) (hδ : 0 < δ)
    (hi : δ*m < T.imageDimension) (hr : d^(12*N) ≤ ℓ) :
    ∃ j : Fin 2, Indep D A ((T.raw.contact.cleared z).point j) z
      (insert r ∅) (⌊δ*m/4⌋₊+1) :=
  (T.special hp hd).independent (H.gauss hf hg) hd' hℓ hn hm hN hδ hi hr

end Formal

end BeyondBox.FibreFamily
