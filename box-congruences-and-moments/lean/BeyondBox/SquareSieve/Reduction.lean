module

public import BeyondBox.SquareSieve.Integral
public import BeyondBox.SquareAlgebra.Local
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-!
# Residue degrees at two and three force the required orders
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Icosahedron SquareAlgebra Ideal NumberField

/-- A divisor in a residue field has degree dividing the extension degree.
Only splitting over the ring of integers is needed. -/
theorem reduction_degree {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] {x : Triple} (hd : ¬ (p : ℤ) ∣ x.1)
    (hs : (scaledPoly (x.1 : 𝓞 K) x.2.1 x.2.2).Splits)
    {g : (ZMod p)[X]} (hi : Irreducible g) (hg : g ∣ poly (ZMod p) x) :
    g.natDegree ∣ Module.finrank ℚ K := by
  let q := Ideal.span {(p : ℤ)}
  let : q.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨⟨P,hP,hl⟩⟩ := q.nonempty_primesOver (S := 𝓞 K)
  have : P.IsMaximal := .of_liesOver_isMaximal _ q
  let := Ideal.Quotient.field P
  let e : (ℤ ⧸ q) ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
  let := ((algebraMap (ℤ ⧸ q) (𝓞 K ⧸ P)).comp e.symm.toRingHom).toAlgebra
  have he : P.inertiaDeg ℤ = Module.finrank (ZMod p) (𝓞 K ⧸ P) := by
    rw [inertiaDeg_eq_of_isMaximal q]
    refine Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl _) ?_
    apply RingHom.ext
    intro z
    change algebraMap (ℤ ⧸ q) (𝓞 K ⧸ P) (e.symm (e z)) = _
    rw [e.symm_apply_apply]
    rfl
  have hmain := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn q (𝓞 K) Gal(K/ℚ)
  rw [inertiaDegIn_eq_inertiaDeg q P Gal(K/ℚ),IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K,
    he,← mul_assoc] at hmain
  have h₀ : (x.1 : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd
  have h₁ : (x.1 : 𝓞 K ⧸ P) ≠ 0 := by
    simpa only [map_intCast,map_zero] using (algebraMap (ZMod p) (𝓞 K ⧸ P)).injective.ne h₀
  have h₂ := hs.map (Ideal.Quotient.mk P)
  rw [map_scaled,map_intCast,map_intCast,map_intCast] at h₂
  have h₃ : ((poly (ZMod p) x).map (algebraMap (ZMod p) (𝓞 K ⧸ P))).Splits := by
    rw [poly_map]
    exact split_unscale h₂ h₁
  rw [← hmain]
  exact dvd_mul_of_dvd_right (hi.natDegree_dvd_finrank (h₃.of_dvd
    (Polynomial.map_ne_zero (show poly (ZMod p) x ≠ 0 from (fPoly_monic _ _).ne_zero))
    (Polynomial.map_dvd _ hg))) _

namespace Labels

variable {x : Triple} (L : Labels x)

theorem element_order {p : ℕ} (hp : p.Prime)
    (h : p ∣ Module.finrank ℚ L.field) : ∃ g : GQ, orderOf (L.rep g) = p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [show L.field = fixedOf L.rep.ker from rfl, rank_open L.opened,Subgroup.index_ker] at h
  obtain ⟨y,he⟩ := exists_prime_orderOf_dvd_card' p h
  obtain ⟨g,hg⟩ := y.property
  exact ⟨g, by rw [hg]; exact (orderOf_injective L.rep.range.subtype Subtype.coe_injective y).trans he⟩

/-- Both orders follow from divisibility of the residue degrees at two
and three. No specialization or Frobenius assumption is used here. -/
theorem small_orders (hd : 0 < x.1) (h : SmallPattern x.1 x.2.1 x.2.2) :
    (∃ g : GQ, orderOf (L.rep g) = 3) ∧ (∃ g : GQ, orderOf (L.rep g) = 5) := by
  have : NumberField L.field := number_open L.opened
  have : IsGalois ℚ L.field := galois_open L.opened
  constructor
  · apply L.element_order Nat.prime_three
    have h3 : (X ^ 3 + X ^ 2 - 1 : (ZMod 3)[X]).natDegree = 3 := by compute_degree!
    rw [← h3]
    apply reduction_degree (x := x) h.unit₃ (L.split_integral hd) h.irreducible₃
    rw [poly,axisU,axisV,h.reduction₃]
    exact dvd_mul_left _ _
  · apply L.element_order (by decide)
    have h5 : (poly (ZMod 2) x).natDegree = 5 := fPoly_deg _ _
    rw [← h5]
    exact reduction_degree (x := x) h.unit₂ (L.split_integral hd) h.irreducible₂ dvd_rfl

end Labels

end BeyondBox.SquareSieve
