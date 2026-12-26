module

public import BeyondBox.Generic.Equations
public import BeyondBox.Smooth.Chain
public import BeyondBox.Jacobian.Partial

/-!
# The equations for a lift of the differential of a projection

These equations are polynomial identities. Mapping, lifting and
specializing them never requires a bound for an elimination ideal.
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.Generic

variable {ι σ η I R L : Type*} [Fintype ι] [Fintype σ] [Fintype η]
  [CommRing R] [Field L] {F : I → Type*} [∀ x, Field (F x)] {a : ℕ}

def lin (P : MvPolynomial ι R) (f b : ι → R[X]) :=
  ∑ i, MvPolynomial.aeval f (MvPolynomial.pderiv i P) * b i

def Lift (P : σ → MvPolynomial ι R) (f : ι → R[X]) (π : η → ι) (a : ℕ) : Prop :=
  ∃ b : η → ι → R[X], (∀ j i, (b j i).natDegree ≤ a) ∧
    (∀ j i, (b j (π i)).eval 0 = if i = j then 1 else 0) ∧
    ∀ j s, lin (P s) f (b j) = 0

def push {S : Type*} [CommRing S] (q : R →+* S) (f : ι → R[X]) : ι → S[X] :=
  fun i => (f i).map q

omit [Fintype ι] in
theorem map_subst {S : Type*} [CommRing S] (q : R →+* S) (P : MvPolynomial ι R) (f : ι → R[X]) :
    (MvPolynomial.aeval f P).map q = MvPolynomial.aeval (push q f) (P.map q) := by
  exact MvPolynomial.map_aeval_eq_aeval_map q (mapRingHom q)
    (by apply RingHom.ext; intro r; exact (map_C q).symm) P f

theorem map_lin {S : Type*} [CommRing S] (q : R →+* S)
    (P : MvPolynomial ι R) (f b : ι → R[X]) :
    (lin P f b).map q = lin (P.map q) (push q f) (push q b) := by
  change (mapRingHom q) (lin P f b) = _
  rw [lin,map_sum,lin]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,MvPolynomial.pderiv_map]
  exact congrArg (· * _) (map_subst q _ f)

omit [Fintype σ] [Fintype η] in
theorem derivation_lift (q : R →+* L) (P : σ → MvPolynomial ι R) (f : ι → L[X])
    (π : η → ι) (hd : ∀ i, (f i).natDegree ≤ a)
    (he : ∀ s, MvPolynomial.aeval f ((P s).map q) = 0)
    (D : η → Derivation ℤ L L) (hc : ∀ j r, D j (q r) = 0)
    (hp : ∀ j i, D j ((f (π i)).eval 0) = if i = j then 1 else 0) :
    Lift (fun s => (P s).map q) f π a := by
  refine ⟨fun j i => vary (D j) (f i),fun j i => (degree_vary _ _).trans (hd i),
    fun j i => (vary_at_zero _ _).trans (hp j i),fun j s => ?_⟩
  have h := Smooth.chain q (P s) f (vary (D j))
    (fun r => by rw [vary_constant,hc,map_zero]) (fun _ _ => map_add _ _ _)
    (fun A B => by rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]; ring)
  rw [he,map_zero] at h
  simpa only [lin,MvPolynomial.pderiv_map] using h.symm

end BeyondBox.Generic
