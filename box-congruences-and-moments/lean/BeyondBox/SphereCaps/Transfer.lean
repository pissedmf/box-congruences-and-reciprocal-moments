module

public import BeyondBox.SphereCaps.Comparison
public import BeyondBox.SphereCaps.Conditions
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Restricting the fixed open to every nonzero level
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BeyondBox.SphereBands
open scoped Classical

namespace BeyondBox.SphereCaps

variable {Q : Form} {t : ℕ} {P : Multi t} {c : Vec ℚ}
  {u : ℚ} {b : ℕ} {w : Vec ℤ}

def sectionMap (b : ℕ) (w : Vec ℤ) (p : Fin t × Fin 3) : Multi t :=
  C (b : ℂ) * X p - C (w p.2 : ℂ)

theorem section_degree (b : ℕ) (w : Vec ℤ) (p : Fin t × Fin 3) :
    (sectionMap b w p).totalDegree ≤ 1 := by
  apply (totalDegree_sub _ _).trans
  apply max_le _ (by rw [totalDegree_C]; exact Nat.zero_le _)
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])

/-- Scaling all blocks by one scalar reaches every prescribed nonzero level. -/
theorem proper_section (hp : ProperForm Q P) (hb : 0 < b)
    (hw : ∀ i, (b : ℚ) * c i = (w i : ℚ)) (hu : 0 < u) :
    ∃ x : Fin t → Vec ℂ, (∀ i, x i ∈ locus Q c u) ∧
      eval (Function.uncurry x) (eval₂Hom C (sectionMap b w) P) ≠ 0 := by
  obtain ⟨⟨d,hd⟩,v₀,a₀,hv₀,hn₀⟩ := hp
  obtain ⟨v,a,ha,hv,hn⟩ := avoid_zero_value _ Q.move hv₀ hn₀
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((u : ℂ) / a) (n := 2) (by decide)
  have hzu : (u : ℂ) / a ≠ 0 := div_ne_zero (by exact_mod_cast hu.ne') ha
  have hz₀ : z ≠ 0 := by intro h; exact hzu (by rw [← hz,h]; simp)
  let x : Fin t → Vec ℂ := fun i k => z * v (i,k) + c k
  refine ⟨x,?_,?_⟩
  · intro i
    change Q.q (fun k => x i k - (c k : ℂ)) = (u : ℂ)
    simp only [x,add_sub_cancel_right]
    rw [Q.q_scale,hv,hz,div_mul_cancel₀ _ ha]
  rw [eval_section]
  have e : (fun i => eval (Function.uncurry x) (sectionMap b w i)) = ((b : ℂ) * z) • v := by
    funext i
    have hwi : (b : ℂ) * (c i.2 : ℂ) = (w i.2 : ℂ) := by exact_mod_cast hw i.2
    simp only [sectionMap,map_sub,map_mul,eval_C,eval_X,Function.uncurry,x,Pi.smul_apply,
      smul_eq_mul]
    rw [← hwi]
    ring
  rw [e,hd.eval_smul]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by exact_mod_cast hb.ne') hz₀)) hn

/-- The final restriction has rational coefficients even though it is
enough to certify properness of the fixed open over the complex field. -/
theorem cut_from_tuples (hp : ProperForm Q P) (hb : 0 < b)
    (hw : ∀ i, (b : ℚ) * c i = (w i : ℚ)) (hu : 0 < u)
    {S : Finset (Vec ℤ)} (h : ∀ x : Fin t → Vec ℤ, (∀ i, x i ∈ S) →
      eval (fun i => (clear b w x i : ℂ)) P = 0) :
    HasEquation S (locus Q c u) P.totalDegree := by
  apply complex_tensor_kernel (degree_section P (sectionMap b w) (section_degree b w))
    (proper_section hp hb hw hu)
  intro x hx
  rw [eval_section]
  simpa [sectionMap,clear] using h x hx

end BeyondBox.SphereCaps
