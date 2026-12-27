module

public import BeyondBox.FibreFamily.Band

/-!
# Derivatives of the original contact equation after clearing poles
-/

@[expose] public section

noncomputable section

open Finset Filter Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size BeyondBox.Jacobian BeyondBox.Jet
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K}
  {z r : K} {m b d : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m}

/-- Degree and pole data for the equation itself, separate from the
contact and gradient conditions. -/
structure Control (C : Contact R γ d b) : Prop where
  degree : C.equation.totalDegree ≤ d
  coefficients : ∀ e, Band D A (C.equation.coeff e : K[X])
    (b * (1 / (m:ℝ))) ((d+1)*b + 2*m)

namespace Contact

variable (C : Contact R γ d b)

def output : K[X] := MvPolynomial.eval₂Hom (fixed r).subtype
  (fun j => (C.base j : K[X]) + X^b * (C.motion j).move) C.equation

def value (z : K) : K := C.output.eval z / z^((d+1)*b)

theorem point_band (j : Fin 2) :
    Band D A ((C.base j : K[X]) + X^b * (C.motion j).move)
      (b * (1 / (m:ℝ))) (b+2*m) := by
  have h := C.bounds (z := (0:K)) j
  refine ⟨fun i => (h i).1,fun i => (h i).2.1,
    (natDegree_add_le _ _).trans (max_le (C.degree j) ?_)⟩
  exact natDegree_mul_le.trans (Nat.add_le_add (by simp) (C.motion j).bounded_move)

theorem output_band (H : Control C) (hb : b ≤ m) :
    Band D A C.output (((d:ℝ)+1)*(b*(1/(m:ℝ)))) ((4*d+3)*m) := by
  have he := Band.plane (fixed r).subtype C.equation H.degree _
    (show 0 ≤ b*(1/(m:ℝ)) by positivity)
    (fun e _ => H.coefficients e) C.point_band
  exact he.weak (by linarith) (by nlinarith)

theorem variations {S : Set K} {B : Derivation ℤ K K}
    (h : Allowed D A z S B) (H : Control C) (hb : b ≤ m) (n : ℕ) :
    ∃ p : K[X], Band D A p (((d:ℝ)+1)*(b*(1/(m:ℝ)))) ((4*d+3)*m) ∧
      X^(m+(d+1)*b) ∣ p ∧ jet B n (C.value z) = p.eval z / z^((d+1)*b) := by
  induction n with
  | zero => exact ⟨C.output,C.output_band H hb,C.order,rfl⟩
  | succ n ih =>
    obtain ⟨p,hp,ha,he⟩ := ih
    refine ⟨_,hp.coeff_action h,Osculation.vary_dvd B ha,?_⟩
    rw [step,he,div_eq_mul_inv,Derivation.leibniz,evaluate _ h.fixed,
      Derivation.leibniz_inv,Derivation.leibniz_pow,h.fixed]
    simp [div_eq_mul_inv,mul_comm]

theorem representative {S : Set K} {B : Derivation ℤ K K}
    (h : Allowed D A z S B) (H : Control C) (hb : b ≤ m)
    (n : ℕ) (hn : D.Exact (n.factorial : K) 0) :
    ∃ p : Polynomial A, p.natDegree ≤ (4*d+3)*m ∧ X^(m+(d+1)*b) ∣ p ∧
      (∀ i, D.high (p.coeff i) (-(((d:ℝ)+1)*(b*(1/(m:ℝ)))))) ∧
      (aeval z p / z^((d+1)*b)) * n.factorial = jet B n (C.value z) := by
  obtain ⟨f,hf,ha,he⟩ := C.variations h H hb n
  have hi := hn.reciprocal
  rw [neg_zero] at hi
  obtain ⟨p,hp,hd,hdv,hg⟩ := (hf.normalize (A.inv_mem (natCast_mem _ _)) hi).descend z
    (dvd_mul_of_dvd_right ha _)
  refine ⟨p,hd,hdv,hg,?_⟩
  rw [hp,eval_mul,eval_C,he,div_eq_mul_inv,div_eq_mul_inv,
    mul_assoc (n.factorial:K)⁻¹,mul_right_comm (n.factorial:K)⁻¹,
    inv_mul_cancel₀ hn.nz,one_mul]

end Contact

end BeyondBox.FibreFamily
