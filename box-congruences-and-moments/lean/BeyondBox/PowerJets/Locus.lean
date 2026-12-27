module

public import BeyondBox.PowerJets.Jets

/-!
# The product jet locus in the affine spectrum and its codimension
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.PowerJets

variable {ι η : Type} (k : Type) [Field k] [CharZero k] {m : ℕ}

/-- Underlying closed locus of length-`m` jets on the hypersurface `H = 0`. -/
def vanishing (m : ℕ) (H : Form ι) : Set (PrimeSpectrum (JetRing k ι m)) :=
  {p | ∀ n : Fin m, (universal k m H).coeff n.val ∈ p.asIdeal}

variable [Fintype η]

/-- Inverse image of the coordinate subspace on which the first `b j`
coefficients of coordinate `j` vanish for each `j`. -/
def simultaneous (F : η → Form ι) (b : Profile η m) : Set (PrimeSpectrum (JetRing k ι m)) :=
  {p | ∀ i ∈ indices b, morphism k F m (MvPolynomial.X i) ∈ p.asIdeal}

variable {k}

private def atPrime (p : PrimeSpectrum (JetRing k ι m)) :
    Form ι →+* (JetRing k ι m ⧸ p.asIdeal)[X] :=
  (mapRingHom (Ideal.Quotient.mk p.asIdeal)).comp (universal k m)

private theorem order_iff (p : PrimeSpectrum (JetRing k ι m)) (H : Form ι)
    (a : ℕ) (ha : a ≤ m) :
    X^a ∣ atPrime p H ↔ ∀ n : Fin m, n.val < a →
      (universal k m H).coeff n.val ∈ p.asIdeal := by
  change X^a ∣ (universal k m H).map (Ideal.Quotient.mk p.asIdeal) ↔ _
  simp only [X_pow_dvd_iff, coeff_map, Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨fun h n hn => h n.val hn, fun h n hn => h ⟨n, hn.trans_le ha⟩ hn⟩

private theorem mem_simultaneous (p : PrimeSpectrum (JetRing k ι m)) (F : η → Form ι)
    (b : Profile η m) :
    p ∈ simultaneous k F b ↔ ∀ j, X^(b.val j).val ∣ atPrime p (F j) := by
  simp only [simultaneous, Set.mem_ofPred_eq, mem_indices, morphism,
    MvPolynomial.eval₂Hom_X']
  constructor
  · intro h j
    exact (order_iff p (F j) _ (Nat.le_of_lt_succ (b.val j).isLt)).mpr
      fun n hn => h (j,n) hn
  · rintro h ⟨j,n⟩ hn
    exact (order_iff p (F j) _ (Nat.le_of_lt_succ (b.val j).isLt)).mp (h j) n hn

/-- The equality holds on the whole spectrum, including non-closed points.
It does not require a flatness assumption. -/
theorem vanishing_prod (F : η → Form ι) (m : ℕ) :
    vanishing k m (∏ j, F j) = ⋃ b : Profile η m, simultaneous k F b := by
  ext p
  have h (H : Form ι) : p ∈ vanishing k m H ↔ X^m ∣ atPrime p H := by
    rw [order_iff p H m le_rfl]
    exact ⟨fun hp n _ => hp n, fun hp n => hp n n.isLt⟩
  simp only [h, map_prod, divides_prod, Set.mem_iUnion, mem_simultaneous]

variable [Finite ι] {F : η → Form ι}

/-- Each profile prescribes `m` different coefficients of the target jet.
Flatness ensures at least this codimension on the source. -/
theorem simultaneous_codim (hf : FlatJets k F) (hm : 0 < m) (b : Profile η m) :
    Codim (simultaneous k F b) m := by
  intro p hp
  have h := flat_height k (morphism k F m) (hf m hm) (indices b) p hp
  rwa [card_indices] at h

/-- A jet-flat polynomial map pulls back the union of the target coordinate
hyperplanes to a hypersurface satisfying every jet codimension test. -/
theorem product_codim (hf : FlatJets k F) (m : ℕ) (hm : 0 < m) :
    Codim (vanishing k m (∏ j, F j)) m := by
  rw [vanishing_prod]
  exact Codim.iUnion (simultaneous_codim hf hm)

end BeyondBox.PowerJets
