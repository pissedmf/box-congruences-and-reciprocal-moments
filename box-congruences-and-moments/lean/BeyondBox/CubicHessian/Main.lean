module

public import BeyondBox.CubicHessian.Central
public import BeyondBox.CubicHessian.Map
public import BeyondBox.CubicHessian.Deform
public import BeyondBox.CubicHessian.Dual
public import Mathlib.Tactic.FinCases

/-!
# Nonvanishing of the signed differential for four translated cubic sheets
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicHessian

open Icosahedron SquareAlgebra MvPolynomial

variable {K : Type*} [Field K]

def test (b : Fin 4 → K × K) : MvPolynomial Slots K :=
  certificate (fun i => 1 + X none*C (b i).1)
    (fun i => X none*C (b i).2) (fun i => X (some i))

theorem eval_test (b : Fin 4 → K × K) (t : K) (x : Fin 4 → K) :
    aeval (line t x) (test b) =
      certificate (fun i => 1+t*(b i).1) (fun i => t*(b i).2) x := by
  let φ : MvPolynomial Slots K →+* K := eval (line t x)
  change φ (test b) = _
  rw [test,map_certificate]
  congr 1 <;> funext i <;> simp [φ,line]

theorem at_infinity [IsAlgClosed K] (hchar : (64980000 : K) ≠ 0) (b : Fin 4 → K × K) :
    ∃ x : Fin 4 → K, (∀ i, R 1 0 (x i) = 0) ∧ aeval (line 0 x) (test b) ≠ 0 := by
  obtain ⟨x,y,hx,hy,hd⟩ := central_pair hchar
  let v : Fin 4 → K := ![x,y,y,y]
  have h (i : Fin 4) : R 1 0 (v i) = 0 := by fin_cases i <;> first | exact hx | exact hy
  refine ⟨v,h,?_⟩
  rw [eval_test]
  simp only [zero_mul,add_zero]
  rw [certificate_iff (fun i => central_simple hchar (h i))]
  exact ⟨fun _ => (central_units hchar).2.2, by simpa [phase,v] using hd⟩

private theorem convert_phase (d u v : Fin 4 → K) {a : K} (ha : a ≠ 0) :
    phase (fun i => a*d i) (fun i => a*u i) (fun i => a^3*v i) = a • phase d u v := by
  simp only [phase, scale_hessian ha, smul_add, smul_sub]

/-- Any four shifts admit a smooth point where the signed gradient has
invertible differential. Distinctness of the shifts is needed only for
the separate integrality argument. -/
theorem exists_regular_sheet [IsAlgClosed K] (hchar : (64980000 : K) ≠ 0)
    (b : Fin 4 → K × K) :
    ∃ (d u : K) (v : Fin 4 → K),
      (∀ i, R (d+(b i).1) (u+(b i).2) (v i) = 0 ∧
        (d+(b i).1) * J (d+(b i).1) (u+(b i).2) ≠ 0) ∧
      det (signedHessian d u b v) ≠ 0 := by
  obtain ⟨x,hx,hp⟩ := at_infinity hchar b
  obtain ⟨t,v,ht,hr,hf⟩ := deform b x hx (fun i => central_simple hchar (hx i)) _ hp
  rw [eval_test] at hf
  let d (i : Fin 4) := 1+t*(b i).1
  let u (i : Fin 4) := t*(b i).2
  have hj (i : Fin 4) : d i * J (d i) (u i) ≠ 0 := by
    unfold certificate at hf
    exact prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hf).1 i (mem_univ _)
  have hv (i : Fin 4) : Rv (d i) (u i) (v i) ≠ 0 :=
    R_simple _ _ _ (central_units hchar).1 (hj i) (hr i)
  have hn := ((certificate_iff hv).mp hf).2
  have ha := inv_ne_zero ht
  have hd (i : Fin 4) : t⁻¹*d i = t⁻¹ + (b i).1 := by
    dsimp only [d]
    rw [mul_add, mul_one, inv_mul_cancel_left₀ ht]
  have hu (i : Fin 4) : t⁻¹*u i = 0 + (b i).2 := by
    dsimp only [u]
    rw [inv_mul_cancel_left₀ ht, zero_add]
  refine ⟨t⁻¹, 0, fun i => (t⁻¹)^3*v i, fun i => ?_, ?_⟩
  · rw [← hd i, ← hu i, R_weight, J_weight]
    exact ⟨by rw [show R (d i) (u i) (v i) = 0 from hr i, mul_zero],
      mul_ne_zero (mul_ne_zero ha (mul_ne_zero_iff.mp (hj i)).1)
        (mul_ne_zero (pow_ne_zero _ ha) (mul_ne_zero_iff.mp (hj i)).2)⟩
  · change det (phase (fun i => t⁻¹+(b i).1) (fun i => 0+(b i).2)
      (fun i => (t⁻¹)^3*v i)) ≠ 0
    rw [← funext hd, ← funext hu, convert_phase _ _ _ ha, scale_det]
    exact mul_ne_zero (pow_ne_zero _ ha) hn

end BeyondBox.CubicHessian
