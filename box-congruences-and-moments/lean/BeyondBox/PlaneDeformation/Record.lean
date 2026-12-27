module

public import BeyondBox.PlaneDeformation.Chop
public import BeyondBox.PlaneEstimate.Base
public import BeyondBox.CurveValuation.Flags

/-!
# A homogeneous list of plane coefficients and its two readings
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation

open Sparse PlaneEstimate MvPolynomial FibreFamily

abbrev Monomials (d : ℕ) := ↥((shape d).filter fun e => e 0 + e 1 ≤ d)

abbrev Slots (D : Index → Type) (d : ℕ) := (Σ i, D i) ⊕ Index ⊕ Monomials d

variable {D : Index → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

def record (d : ℕ) (a : Maps D PlaneRows p) (s : Values PlaneRows p)
    (G : MvPolynomial Index (ZMod p)) : Slots D d → ZMod p :=
  Sum.elim (fun u => a u.1 (Pi.single u.2 1) ()) (Sum.elim (coord s) (fun e => G.coeff e.val))

def poly (q : Slots D d → R) : MvPolynomial Index R :=
  ∑ e : Monomials d, monomial e.val (q (.inr (.inr e)))

def linear (q : Slots D d → R) (i : Index) (x : D i → R) :=
  ∑ j, x j * q (.inl ⟨i,j⟩)

def affine (q : Slots D d → R) (x : (Σ i, D i) → R) (i : Index) :=
  linear q i (fun j => x ⟨i,j⟩) + q (.inr (.inl i))

omit [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem coeff_poly (q : Slots D d → R) (e : Exponent) :
    (poly q).coeff e = if h : e ∈ (shape d).filter (fun a => a 0+a 1 ≤ d)
      then q (.inr (.inr ⟨e,h⟩)) else 0 := by
  rw [poly,coeff_sum]
  split
  · rename_i h
    rw [sum_eq_single_of_mem (⟨e,h⟩ : Monomials d) (mem_univ _),coeff_monomial,
      ite_eq_left rfl]
    intro b _ hb
    rw [coeff_monomial,ite_eq_right (fun he => hb (Subtype.ext he.symm))]
  rename_i h
  refine sum_eq_zero fun a _ => ?_
  rw [coeff_monomial,ite_eq_right (fun he : e = a.val => h (he.symm ▸ a.property))]

omit [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem degree (q : Slots D d → R) : (poly q).totalDegree ≤ d := by
  rw [totalDegree]
  apply Finset.sup_le
  intro e he
  have hn := mem_support_iff.mp he
  rw [coeff_poly] at hn
  split at hn
  · rename_i h
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]
    exact (mem_filter.mp h).2
  exact False.elim (hn rfl)

variable (a : Maps D PlaneRows p) (s : Values PlaneRows p) (G : MvPolynomial Index (ZMod p))
  {q : Slots D d → ℤ} (hq : ∀ i, (q i : ZMod p) = record d a s G i)

include hq in
omit [∀ i, Fintype (D i)] in
theorem recorded (h : G.totalDegree ≤ d) : (poly q).map (Int.castRingHom (ZMod p)) = G := by
  ext e
  rw [coeff_map,coeff_poly]
  split
  · exact hq _
  rename_i hn
  rw [map_zero,eq_comm,← notMem_support_iff]
  intro he
  have ht := (le_totalDegree he).trans h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at ht
  exact hn (mem_filter.mpr ⟨in_shape ht,ht⟩)

include hq in
theorem reduced (i : Index) (x : D i → ℤ) :
    ((linear q i x:ℤ) : ZMod p) = a i x () := by
  have h : ∑ j, x j • (Pi.single j (1:ℤ) : D i → ℤ) = x := by
    simp_rw [← Pi.single_zsmul,zsmul_eq_mul,mul_one]
    exact univ_sum_single x
  have he := congrArg (fun u => a i u ()) h
  simp only [map_sum,Finset.sum_apply,map_zsmul] at he
  simp only [Pi.smul_apply,zsmul_eq_mul] at he
  simp only [linear,Int.cast_sum,Int.cast_mul,hq,record,Sum.elim_inl]
  exact he

include hq in
theorem output (x : (Σ i, D i) → ℤ) :
    Int.castRingHom (ZMod p) ∘ affine q x =
      coord (observe a s (BaseCase.Layout.unflatten D x)) := by
  funext i
  rw [Function.comp_apply,affine,map_add]
  exact congrArg₂ (· + ·) (reduced a s G hq _ _) (hq _)

end BeyondBox.PlaneDeformation
