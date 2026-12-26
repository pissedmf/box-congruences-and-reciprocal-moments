module

public import BeyondBox.Curves.Copies

/-!
# Applying the existing box library to polynomial systems over a prime field
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BoxMoments
open scoped Classical

namespace BeyondBox.Curves

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
  {Λ : Finset (ι → ℕ)} {p k : ℕ} [Fact p.Prime]

abbrev Closure (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)
abbrev Poly (p : ℕ) [Fact p.Prime] := Polynomial (Closure p)
abbrev Equations (ι : Type*) (p : ℕ) := List (MvPolynomial ι (ZMod p))

def Root (F : Equations ι p) (x : ι → ZMod p) :=
  ∀ P ∈ F, eval x P = 0

def OnPath (F : Equations ι p) (k : ℕ) (x : ι → ZMod p) (f : ι → Poly p) :=
  (∀ j, (f j).natDegree ≤ k) ∧
  (∀ j, (f j).eval 0 = algebraMap (ZMod p) (Closure p) (x j)) ∧
  ∀ P ∈ F, eval₂Hom (Polynomial.C.comp (algebraMap (ZMod p) (Closure p))) f P = 0

def Rigid (F : Equations ι p) (k : ℕ) (x : ι → ZMod p) :=
  ∀ f, OnPath F k x f → ∀ j, (f j).natDegree = 0

def liftPoint (x : ι → ZMod p) (i : ι) : ℤ := (x i).val

omit [Fintype ι] [DecidableEq ι] in
theorem lift_injective : Function.Injective (liftPoint (ι := ι) (p := p)) := by
  intro x y h
  exact funext fun i => ZMod.val_injective p (Int.ofNat_inj.mp (congrFun h i))

omit [DecidableEq ι] in
theorem good {F : Equations ι p} {x : ι → ZMod p}
    (hf : ∀ P ∈ F, BoxMoments.Grid.Supported Λ P) (hx : Root F x) (hr : Rigid F k x) :
    Path.Good Λ (Path.system F) k (liftPoint x) := by
  apply Path.system_good _ _ hf
  · intro P hP
    simpa only [liftPoint,cast_lift] using hx P hP
  · intro q hq hd f hu he hf'
    have hqp := (Nat.prime_dvd_prime_iff_eq hq.out (Fact.out : p.Prime)).mp hd
    subst q
    refine hr f ⟨hu,?_,?_⟩
    · intro j
      rw [he]
      exact (map_intCast (algebraMap (ZMod p) (Closure p)) (liftPoint x j)).symm.trans
        (congrArg _ (cast_lift (x j)))
    · intro P hP
      have h := hf' P hP
      simpa only [Path.reduce,ZMod.castHom_self,RingHom.comp_id] using h

def lengths (S : ι → Finset (ZMod p)) (j : ι) : ℝ := (S j).card

def penalty (S : ι → Finset (ZMod p)) (L : ι → ℝ) := ∏ i, (S i).card / L i

omit [DecidableEq ι] [Fact p.Prime] in
theorem penalty_exact {S : ι → Finset (ZMod p)} (hs : ∀ i, (S i).Nonempty) :
    penalty S (lengths S) = 1 := by
  exact prod_eq_one fun i _ => div_self (Nat.cast_ne_zero.mpr (hs i).card_pos.ne')

theorem scaled {F : Equations ι p} {S : ι → Finset (ZMod p)} {B : ℝ}
    (hc : Sparse.Comparison p (fun j => lifts (S j)) Λ k B)
    (hs : ∀ i, (S i).Nonempty) {L : ι → ℝ}
    (hp : ∀ i, 1 ≤ L i) (hv : ∀ i, L i ≤ (S i).card) (hl : Path.Fits Λ L p)
    (hf : ∀ P ∈ F, BoxMoments.Grid.Supported Λ P)
    (E : Finset (ι → ZMod p)) (he : E ⊆ box S)
    (hx : ∀ x ∈ E, Root F x) (hr : ∀ x ∈ E, Rigid F k x) :
    (E.card : ℝ) ≤ B * penalty S L := by
  have hm : E.image liftPoint ⊆ box (fun j => lifts (S j)) := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact mem_box.mpr fun i => mem_image_of_mem _ (mem_box.mp (he hy) i)
  have hh (x) (h : x ∈ E.image liftPoint) : Path.Good Λ (Path.system F) k x := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact good hf (hx _ hy) (hr _ hy)
  have hu (i) : L i ≤ (lifts (S i)).card := by rw [card_lifts]; exact hv i
  have h := Sparse.lengths hc (fun i => (hs i).image _) (fun i => lifts_inj (S i))
    _ hp hu hl _ _ hm hh
  simpa only [card_image_of_injective _ lift_injective, card_lifts, penalty] using h

theorem scalar {F : Equations ι p} {S : ι → Finset (ZMod p)} {B : ℝ}
    (hc : Sparse.Comparison p (fun j => lifts (S j)) Λ k B)
    (hs : ∀ i, (S i).Nonempty) (hl : Path.Fits Λ (lengths S) p)
    (hf : ∀ P ∈ F, BoxMoments.Grid.Supported Λ P)
    (E : Finset (ι → ZMod p)) (he : E ⊆ box S)
    (hx : ∀ x ∈ E, Root F x) (hr : ∀ x ∈ E, Rigid F k x) :
    (E.card : ℝ) ≤ B := by
  have hp (i) : 1 ≤ lengths S i := Nat.one_le_cast.mpr (hs i).card_pos
  simpa only [penalty_exact hs,mul_one] using
    scaled hc hs hp (fun _ => le_rfl) hl hf E he hx hr

end BeyondBox.Curves
