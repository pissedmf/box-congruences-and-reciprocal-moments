module

public import BeyondBox.FibreFamily.Tests
public import BeyondBox.FibreFamily.Original

/-!
# From the initial witnesses to the moved test values
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D W : Scale K} {A : Subfield K}
  {z r : K} {m b d : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m} {t : ℝ}

namespace Contact

variable (C : Contact R γ d b)

def before (z : K) : Fin 2 ⊕ Exponent → K :=
  Sum.elim (fun j => (C.base j : K[X]).eval z / z^b) (C.scalar z)

def after (z : K) : Fin 2 ⊕ Exponent → K :=
  Sum.elim (C.cleared z).point (C.scalar z)

theorem close (Q : Control C) (H : Depth D W A z t) (i : Fin 2 ⊕ Exponent) :
    Close W (C.before z i) (C.after z i)
      (((d:ℝ)+1)*b*(1/(m:ℝ)+t)) (C.l*t) := by
  have hz := W.lower H.parameter.high H.nonneg
  have ht := mul_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b) H.nonneg
  have ha : 0 ≤ (d:ℝ)*b*(1/(m:ℝ)+t) :=
    mul_nonneg (by positivity) (add_nonneg (by positivity) H.nonneg)
  cases i with
  | inl j =>
    let f := (C.base j : K[X]).eval z / z^b
    let u := (C.motion j).move.eval z
    change Close W f (f+u) _ _
    have hf : W.high f (-(((d:ℝ)+1)*b*(1/(m:ℝ)+t))) := by
      have h : W.high ((C.base j : K[X]).eval z) (-(b * (1/(m:ℝ)))) := by
        refine eval_high hz fun i => H.extension _ (C.ground _ _) _ ?_
        exact D.lower (C.lower j i) (by have : (0:ℝ) ≤ i * (1/(m:ℝ)) := by positivity
                                        linarith)
      dsimp only [f]
      rw [div_eq_mul_inv]
      exact W.lower (W.mul h (H.parameter.pow b).reciprocal) (by linarith)
    have hu : W.high u (C.l*t) := (C.motion j).displacement H (C.starts j)
    have hb : 0 ≤ ((d:ℝ)+1)*b*(1/(m:ℝ)+t) :=
      mul_nonneg (by positivity) (add_nonneg (by positivity) H.nonneg)
    have hl := mul_nonneg (Nat.cast_nonneg C.l : (0:ℝ) ≤ C.l) H.nonneg
    refine ⟨hf,W.add hf (W.lower hu (by linarith)),?_⟩
    rw [add_sub_cancel_left]
    exact W.lower hu (by linarith)
  | inr e =>
    apply Close.same
    have h := Q.coefficients e
    have hh := eval_high hz (fun i => H.extension _ (h.ground i) _ (h.high i))
    have hv := (H.parameter.pow b).pow (e 0 + e 1)
    have hd : 0 ≤ ((e 0 + e 1:ℕ):ℝ) * (b*t) := mul_nonneg (Nat.cast_nonneg _) ht
    have hu := mul_nonneg (by positivity : 0 ≤ (d:ℝ)*b) (by positivity : 0 ≤ 1/(m:ℝ))
    change W.high (C.scalar z e) _
    rw [scalar,div_eq_mul_inv]
    refine W.lower (W.mul (W.mul hh hv.high) (H.parameter.pow ((d+1)*b)).reciprocal) ?_
    push_cast
    push_cast at hd
    linarith

theorem test (Q : Control C) (H : Depth D W A z t)
    (P : MvPolynomial (Fin 2 ⊕ Exponent) ℤ)
    {a c : ℕ} {p : K[X]} (h : Witness D A p m c a)
    (he : MvPolynomial.eval₂Hom (Int.castRingHom K) (C.before z) P = p.eval z / z^c)
    (hs : ((a:ℝ)-c)*(1/m+t) < C.l*t - P.totalDegree * (((d:ℝ)+1)*b*(1/m+t))) :
    W.Exact (MvPolynomial.eval₂Hom (Int.castRingHom K) (C.after z) P)
      (((a:ℝ)-c)*(1/m+t)) := by
  have hb : 0 ≤ ((d:ℝ)+1)*b*(1/(m:ℝ)+t) :=
    mul_nonneg (by positivity) (add_nonneg (by positivity) H.nonneg)
  apply (Close.polynomial P hb (C.close Q H)).transfer _ hs
  rw [he]
  exact h.evaluate H

end Contact

end BeyondBox.FibreFamily
