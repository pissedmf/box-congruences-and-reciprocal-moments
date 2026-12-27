module

public import BeyondBox.FibreFamily.Laurent

/-!
# The pole-cleared contact and gradient from Laurent order conditions
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K k : Type} [Field K] [Field k] {a b n d : ℕ}

namespace Laurent

def divided (b : ℕ) (v : Fin 2 → PowerSeries K) :=
  fun i => (t K^b)⁻¹ * includeSeries K (v i)

theorem weighted_value {L : Type} [CommRing L] (a : L) (P : Plane L) (v : Fin 2 → L) :
    MvPolynomial.eval v (weighted (RingHom.id L) a P) =
      MvPolynomial.eval (fun i => a * v i) P :=
  weighted.evaluate _ _ P (RingHom.id L) (RingHom.id L) (fun _ => rfl)
    (fun i => a * v i) v (fun _ => rfl)

theorem value (φ : k →+* K) {P : Plane (PowerSeries k)} (h : P.totalDegree ≤ d)
    (v : Fin 2 → PowerSeries K) :
    includeSeries K (MvPolynomial.eval₂Hom (PowerSeries.map φ) v (clear d b P)) =
      t K^((d+1)*b) * MvPolynomial.eval (divided b v) (equation φ b P) := by
  rw [MvPolynomial.map_eval₂Hom,MvPolynomial.coe_eval₂Hom,← MvPolynomial.eval_map]
  change MvPolynomial.eval _ ((clear d b P).map (embed φ)) = _
  rw [expansion φ h,map_mul,MvPolynomial.eval_C,weighted_value]
  rfl

theorem gradient_value (φ : k →+* K) {P : Plane (PowerSeries k)} (h : P.totalDegree ≤ d)
    (v : Fin 2 → PowerSeries K) (j : Fin 2) :
    includeSeries K (MvPolynomial.eval₂Hom (PowerSeries.map φ) v
      (MvPolynomial.pderiv j (clear d b P))) = t K^(d*b) *
        MvPolynomial.eval (divided b v) (MvPolynomial.pderiv j (equation φ b P)) := by
  rw [MvPolynomial.map_eval₂Hom,MvPolynomial.coe_eval₂Hom,← MvPolynomial.eval_map]
  change MvPolynomial.eval _ ((MvPolynomial.pderiv j (clear d b P)).map (embed φ)) = _
  rw [← MvPolynomial.pderiv_map,expansion φ h,MvPolynomial.pderiv_C_mul,
    weighted.derivative,map_mul,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_C,weighted_value,
    add_mul,one_mul,pow_add,mul_assoc,mul_inv_cancel_left₀ (pow_ne_zero b t_ne_zero)]
  rfl

theorem contact_iff (φ : k →+* K) {P : Plane (PowerSeries k)} (h : P.totalDegree ≤ d)
    (v : Fin 2 → PowerSeries K) :
    PowerSeries.X^(n+(d+1)*b) ∣ MvPolynomial.eval₂Hom (PowerSeries.map φ) v (clear d b P) ↔
      order (MvPolynomial.eval (divided b v) (equation φ b P)) n := by
  rw [Nat.add_comm n]
  exact shift (value φ h v)

theorem gradient_iff (φ : k →+* K) {P : Plane (PowerSeries k)} (h : P.totalDegree ≤ d)
    (v : Fin 2 → PowerSeries K) (j : Fin 2) :
    PowerSeries.X^((d+1)*b+1) ∣ MvPolynomial.eval₂Hom (PowerSeries.map φ) v
      (MvPolynomial.pderiv j (clear d b P)) ↔
      order (MvPolynomial.eval (divided b v) (MvPolynomial.pderiv j (equation φ b P))) (b+1) := by
  rw [add_mul,one_mul,add_assoc]
  exact shift (gradient_value φ h v j)

end Laurent

end BeyondBox.FibreFamily
