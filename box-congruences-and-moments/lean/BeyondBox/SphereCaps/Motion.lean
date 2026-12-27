module

public import BeyondBox.SphereCaps.Form
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic.FieldSimp

/-!
# Moving away from the zero fibre of the equal-norm cone
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.SphereCaps

variable {d t : ℕ}

/-- A complex equation imposes at most two real linear constraints. -/
theorem orthogonal_real (hd : 3 ≤ d) (a : Fin d → ℂ) :
    ∃ w : Fin d → ℝ, w ≠ 0 ∧ ∑ i, a i * w i = 0 := by
  let L : (Fin d → ℝ) →ₗ[ℝ] ℂ := {
    toFun := fun x => ∑ i, a i * x i
    map_add' := by intro x y; simp [mul_add,sum_add_distrib]
    map_smul' := by
      intro r x
      simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,RingHom.id_apply,
        Complex.real_smul,mul_sum]
      exact sum_congr rfl fun i _ => by ring }
  by_contra! h
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    exact fun v hv => by_contra fun hn => h v hn hv
  have hh := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_pi,Fintype.card_fin,Complex.finrank_real_complex] at hh
  omega

theorem line_avoid {ι : Type} {P : MvPolynomial ι ℂ} {v : ι → ℂ} (h : eval v P ≠ 0)
    (w : ι → ℂ) : ∃ s : ℂ, s ≠ 0 ∧ eval (fun i => v i + s*w i) P ≠ 0 := by
  let f := fun i => Polynomial.C (v i) + Polynomial.X * Polynomial.C (w i)
  let p := aeval f P
  have he (s : ℂ) : p.eval s = eval (fun i => v i + s*w i) P := by
    have ha : (Polynomial.evalRingHom s).comp (algebraMap ℂ (Polynomial ℂ)) =
        RingHom.id ℂ := RingHom.ext fun _ => Polynomial.eval_C
    change Polynomial.evalRingHom s (aeval f P) = _
    rw [map_aeval,ha]
    simp [f]
    exact congrArg (fun u => eval u P) (funext fun i => congrArg (v i + ·) (mul_comm (w i) s))
  by_contra! hv
  have hz : Polynomial.X * p = 0 := by
    apply Polynomial.funext
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    simp [he,hv s hs]
  have hp := (mul_eq_zero.mp hz).resolve_left Polynomial.X_ne_zero
  have h₀ := he 0
  simp only [hp,Polynomial.eval_zero,zero_mul,add_zero] at h₀
  exact h h₀.symm

theorem avoid_zero_value (q : (Fin d → ℂ) → ℂ)
    (hmove : ∀ x, q x = 0 → ∃ y : Fin d → ℂ, ∀ s : ℂ, q (fun i => x i + s*y i) = s^2)
    {P : MvPolynomial (Fin t × Fin d) ℂ} {v : Fin t × Fin d → ℂ} {a : ℂ}
    (he : ∀ i, q (fun k => v (i,k)) = a) (hn : eval v P ≠ 0) :
    ∃ (w : Fin t × Fin d → ℂ) (b : ℂ), b ≠ 0 ∧
      (∀ i, q (fun k => w (i,k)) = b) ∧ eval w P ≠ 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · choose y hy using fun i => hmove _ (he i)
    obtain ⟨s,hs,hp⟩ := line_avoid hn (fun p => y p.1 p.2)
    exact ⟨fun p => v p + s*y p.1 p.2,s^2,pow_ne_zero _ hs,fun i => hy i s,hp⟩
  exact ⟨v,a,ha,he,hn⟩

theorem Form.move (Q : Form) (v : Vec ℂ) (hv : Q.q v = 0) :
    ∃ w : Vec ℂ, ∀ s : ℂ, Q.q (fun i => v i + s*w i) = s^2 := by
  obtain ⟨u,hu,he⟩ := orthogonal_real (d := 3) le_rfl (Q.grad v)
  let a : ℂ := Real.sqrt (Q.q u)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Q.q_pos hu)).ne'
  let w := fun i => a⁻¹ * (u i : ℂ)
  have hw : Q.q w = 1 := by
    have ht : a^2 = (Q.q (F := ℝ) u : ℂ) := by
      unfold a
      rw [← Complex.ofReal_pow,Real.sq_sqrt (Q.q_nonneg u)]
    unfold w
    rw [Q.q_scale,← Q.q_real_complex,← ht,← mul_pow,inv_mul_cancel₀ ha,one_pow]
  refine ⟨w,fun s => ?_⟩
  have hh : ∑ i, Q.grad v i * (s*w i) = 0 := by
    calc
      _ = (s*a⁻¹) * ∑ i, Q.grad v i * (u i : ℂ) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by unfold w; ring
      _ = 0 := by rw [he,mul_zero]
  change Q.q (v + (fun i => s*w i)) = _
  rw [Q.q_add,hv,Q.q_scale,hw,hh]
  ring

end BeyondBox.SphereCaps
