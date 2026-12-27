module

public import BeyondBox.RadicalBound.Blowup
public import BeyondBox.RadicalBound.Branch
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.Data.Int.Interval

/-!
# Specialization model from primitive coordinates and a fixed chart
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open Real BoxMoments.Geometry

namespace Branch

variable {τ : Type} {H : τ → ℝ} {F : τ → ℕ} {s n : ℕ}

open AlgebraicGeometry CategoryTheory in
/-- The chosen inverse chart is an open immersion. Equality of rational
points in the chart recovers all their affine coordinates. -/
theorem chart_injective {Y : FixedPair} (U : RadicalBound.Affine Y s) :
    Function.Injective U.point := by
  intro f g h
  have hp : Spec.map (CommRingCat.ofHom (U.read f)) ≫ U.affine.j =
        Spec.map (CommRingCat.ofHom (U.read g)) ≫ U.affine.j :=
      congrArg (fun x : InteriorPoint Y.π Y.D => x.val) h
  have he : U.read f = U.read g :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono U.affine.j).mp hp))
  apply Subtype.ext
  apply RingHom.ext
  intro a
  rw [← U.read_map f a, ← U.read_map g a, he]

theorem same_coordinates {Y : FixedPair} {u : Form H F n} {U : Affine Y s}
    {z w : Domain u U} (h : Domain.point z = Domain.point w) :
    u.coord ∘ z.val = u.coord ∘ w.val := by
  let f : U.Point := ⟨MvPolynomial.eval (u.coord ∘ z.val), z.property⟩
  let g : U.Point := ⟨MvPolynomial.eval (u.coord ∘ w.val), w.property⟩
  have he : f = g := chart_injective U (show U.point f = U.point g from h)
  have hfg : MvPolynomial.eval (u.coord ∘ z.val) = MvPolynomial.eval (u.coord ∘ w.val) :=
    congrArg Subtype.val he
  funext i
  simpa only [MvPolynomial.eval_X] using DFunLike.congr_fun hfg (MvPolynomial.X i)

/-- An elementary finite height box independent of the height conjecture. -/
theorem finite_box (u : Form H F n) (X : ℝ) :
    ∃ N : ℕ, ∀ S : Finset τ, (∀ x ∈ S, H x ≤ X) → S.card ≤ N := by
  let I := Icc (-⌈X⌉) ⌈X⌉
  let f (x : τ) := ((u.rep x).a, (u.rep x).b)
  have hi : Function.Injective f := fun _ _ h =>
    u.injective (Pair.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  refine ⟨(I ×ˢ I).card, fun S hS => ?_⟩
  rw [← card_image_of_injective S hi]
  apply card_le_card
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  have hm := (hS x hx).trans (Int.le_ceil X)
  rw [← u.measured, Pair.height, max_le_iff] at hm
  have ha : |(u.rep x).a| ≤ ⌈X⌉ := by exact_mod_cast hm.1
  have hb : |(u.rep x).b| ≤ ⌈X⌉ := by exact_mod_cast hm.2
  exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp ha), mem_Icc.mpr (abs_le.mp hb)⟩

/-- The arithmetic inputs with canonical projective reduction labels. -/
def reduced (u : Form H F n) : BranchFactors.Reduced τ where
  h := H
  h_one := u.growth.one_le
  F := F
  nonzero := u.pos
  r := n
  C := exp u.growth.cost
  C_pos := exp_pos _
  growth t := by
    have ht := u.growth.height_pos t
    have h₀ : 0 < (F t : ℝ) := by exact_mod_cast u.pos t
    rw [← log_le_log_iff h₀ (by positivity), log_mul (exp_pos _).ne' (pow_pos ht n).ne',
      log_exp, log_pow, add_comm]
    exact u.growth.upper t
  finite := finite_box u
  residue p t := (Pair.residue p (u.rep t)).val
  res_le p t := Nat.le_of_lt_succ (Pair.residue p (u.rep t)).isLt

theorem degree_two (n : ℕ) : (n : ℤ) - 2 = (n : ℤ) - (2 : ℕ) := by norm_num

theorem compatibleModel {u : Form H F n} (D : BlowupPresentation u n s) (hs : 3 ≤ s) :
    Match (reduced u) (D.diagonal (j := 2) (degree_two n) hs) where
  invariant := by
    change ∀ z w : Domain u D.inverse, Domain.point z = Domain.point w →
      (∑ i, log (H (z.val i))) = ∑ i, log (H (w.val i))
    intro z w he
    rw [← Domain.log_sum z, ← Domain.log_sum w, same_coordinates (z := z) (w := w) he]
  residue _ _ _ _ h := Fin.ext h

/-- Fully instantiate the specialization-field comparison over the
compatible fixed-pair predicate. No separate residue or height
compatibility conditions are needed. -/
def fromForm {u : Form H F n} (P : Presented u n) :
    BranchFactors.Models pairs (reduced u) :=
  models (A := reduced u) (P.models (j := 2) (degree_two n)) (fun s hs => compatibleModel (P.tuples s hs) hs)

end Branch

end BeyondBox.RadicalBound
