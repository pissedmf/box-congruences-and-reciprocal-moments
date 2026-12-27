module

public import BeyondBox.PlaneDeformation.Tickets
public import BeyondBox.SupportModels.Main

/-!
# Combined ideal and the counting-prime multiplicity
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation

open Asymptotic Geometry Support SupportModels Relative Birational

variable {D : Index → Type} [∀ i, Fintype (D i)] {d E N r : ℕ}
  {S : Scale} {V : Fibre S (Σ i, D i)} {B : SupportModels.Base V}
  {G : B.Chart r (Slots D d)} {pairs : FixedPair → Prop}
  {R : Resolution pairs G}

namespace Principal

variable (G)

def evaluation (z : G.Point) : Option (Fin r) → ℤ
  | none => B.readPrime z.b
  | some j => MvPolynomial.eval (affine z.c (z.x j)) (poly z.c)

abbrev Word (d E r N : ℕ) := Fin N → Fin r → Ticket d E

def product (z : G.Point) (w : Word d E r N) : ℤ :=
  ∏ f, ∏ j, stamp (poly z.c) (affine z.c (z.x j)) (w f j)

def joined (E N : ℕ) (z : G.Point) : Option (Fin r) ⊕ Word d E r N → ℤ :=
  Sum.elim (evaluation G z) (product G z)

def pass (E p : ℕ) (z : G.Point) := ∀ j, valid p E z.c (z.x j)

theorem unit (N : ℕ) {p : ℕ} (hp : p.Prime) (z : G.Point)
    (h : pass G E p z) : Metrics.HasUnit p (joined G E N z) := by
  choose w hw using fun j => (h j).2
  let W : Word d E r N := fun _ => w
  refine ⟨Sum.inr W,?_⟩
  change ¬p ∣ Int.natAbsHom (∏ f : Fin N, ∏ j, stamp (poly z.c) (affine z.c (z.x j)) (W f j))
  rw [map_prod,hp.prime.dvd_finsetProd_iff]
  rintro ⟨_,_,hf⟩
  rw [map_prod,hp.prime.dvd_finsetProd_iff] at hf
  obtain ⟨j,_,hj⟩ := hf
  exact hw j hj

variable {G}

/-- The bad divisor includes a pole allowance and the cleared ideal
of products of gradient and osculation witnesses. On the finite chart
the two generating lists are ordinary integral evaluations. -/
structure Ideals {G : B.Chart r (Slots D d)}
    (R : Resolution pairs G) (E N : ℕ) where
  Z : Relative.Zeros R.B (evaluation G)
  bad : Relative.Div R.B.n
  effective : 0 ≤ bad
  original : Generators ((differenceSection R.B Z.F (N • bad)).product
      (nestedSection (B := R.B) Z.nonnegative (nsmul_nonneg effective N)))
    (fun _ _ => True) (evaluation G)
  added : Generators (nestedSection (B := R.B) Z.nonnegative (nsmul_nonneg effective N))
    (fun _ _ => True) (joined G E N)

namespace Ideals

variable (I : Ideals R E N)

def corrected := differenceSection R.B I.Z.F (N • I.bad)

def frames : Metrics.Frames I.corrected.norm (pass G E) (evaluation G) :=
  Metrics.remove_unit I.original.frames I.added.frames (fun _ hp => unit G N hp)

theorem order {p : ℕ} (hp : p.Prime) (h : p ∉ I.frames.bad)
    (z : G.Point) (hP : B.readPrime z.b = p) (hc : pass G E p z) :
    I.corrected.norm p z = (p:ℝ)⁻¹ := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,hi,hm⟩ := I.frames.integral p h hp z hc
  have hd : ∀ j, (p:ℤ) ∣ evaluation G z j := by
    rintro (_|j)
    · exact dvd_of_eq hP.symm
    exact (hc j).1
  have hu := Metrics.size_le (a := 1) hp (show (p:ℤ)^1 ∣ evaluation G z i by
    rw [pow_one]; exact hd _)
  rw [pow_one] at hu
  have he : Metrics.size p (evaluation G z none) = (p:ℝ)⁻¹ := by
    simp only [evaluation,hP,Metrics.size,Int.cast_natCast,padicNorm.padicNorm_p hp.one_lt,
      Rat.cast_inv,Rat.cast_natCast]
  exact le_antisymm (hi ▸ hu) (he.symm.trans_le ((hm none).trans_eq hi))

end Ideals

end Principal

end BeyondBox.PlaneDeformation
