module

public import BeyondBox.SphereCaps.Metric
public import BeyondBox.SphereCaps.Contract
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Moving a nonrational centre while preserving all squared-distance differences
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.SphereCaps

/-- A rational-linear retraction fixes every rational scalar. -/
def Retracts (L : ℝ →ₗ[ℚ] ℚ) := ∀ t : ℚ, L (t : ℝ) = t

/-- On a specified irrational coordinate the retraction can take any
desired rational value. -/
theorem retraction_at {c : Vec ℝ} (hc : ¬∃ b, Den c b) :
    ∃ j, ∀ t : ℚ, ∃ L : ℝ →ₗ[ℚ] ℚ, Retracts L ∧ L (c j) = t := by
  let i := Algebra.linearMap ℚ ℝ
  have hi : Function.Injective i := Rat.cast_injective
  obtain ⟨f,hf⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hf' (t : ℚ) : f (t : ℝ) = t := DFunLike.congr_fun hf t
  have hne : c ≠ embed (fun j => f (c j)) := by
    intro h
    exact hc (h.symm ▸ den_rat (fun j => f (c j)))
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  refine ⟨j,?_⟩
  intro t
  let d := c j - (f (c j) : ℝ)
  have hd : d ≠ 0 := sub_ne_zero.mpr hj
  let g : ℝ →ₗ[ℚ] ℚ := f.comp ((LinearMap.mul ℚ ℝ d⁻¹).comp (LinearMap.id - i.comp f))
  have hg (x : ℝ) : g x = f (d⁻¹ * (x - (f x : ℝ))) := rfl
  have hg₁ : g (c j) = 1 := by
    rw [hg]
    change f (d⁻¹*d) = _
    rw [inv_mul_cancel₀ hd]
    simpa using hf' 1
  have hg₀ (a : ℚ) : g (a : ℝ) = 0 := by rw [hg,hf',sub_self,mul_zero,map_zero]
  refine ⟨f + (t - f (c j)) • g,?_,?_⟩
  · intro a
    simp [hg₀,hf']
  simp [hg₁]

variable {L : ℝ →ₗ[ℚ] ℚ}

theorem retract_mul (a : ℚ) (x : ℝ) : L ((a : ℝ) * x) = a * L x := by
  change L (a • x) = _
  rw [map_smul,smul_eq_mul]

theorem Form.grad_retract (Q : Form) (c : Vec ℝ) (x : Vec ℤ) :
    L (∑ i, Q.grad c i * (x i : ℝ)) =
      ∑ i, Q.grad (fun k => L (c k)) i * (x i : ℚ) := by
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm, show (x i : ℝ) = ((x i : ℚ) : ℝ) by simp, retract_mul,mul_comm]
  congr 1
  unfold grad
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  change L (((Q.a i j : ℝ) + (Q.a j i : ℝ)) * c j) = (Q.a i j + Q.a j i) * L (c j)
  rw [← Rat.cast_add,retract_mul]

/-- The constant term in the translated quadratic cancels before applying
the retraction. The surviving expression is rational-linear in the centre. -/
theorem Form.retract_equal (Q : Form) (h : Retracts L)
    {x y : Vec ℤ} {c : Vec ℝ} (he : Q.q (offset c x) = Q.q (offset c y)) :
    Q.q (offset (embed (fun i => L (c i))) x) = Q.q (offset (embed (fun i => L (c i))) y) := by
  change Q.q ((fun i => (x i : ℝ)) - c) = Q.q ((fun i => (y i : ℝ)) - c) at he
  rw [q_sub,q_sub] at he
  have hh := congrArg L he
  have hq (v : Vec ℤ) : L (Q.q (fun i => (v i : ℝ))) = Q.q (fun i => (v i : ℚ)) := by
    have hv : Q.q (fun i => (v i : ℝ)) = (Q.q (fun i => (v i : ℚ)) : ℚ) := by
      simpa using (Q.q_rat_real (fun i => (v i : ℚ))).symm
    rw [hv,h _]
  simp only [map_sub,map_add,hq,Q.grad_retract] at hh
  rw [norm_cast,norm_cast]
  apply congrArg ((↑) : ℚ → ℝ)
  let d := fun i => L (c i)
  change Q.q ((fun i => (x i : ℚ)) - d) = Q.q ((fun i => (y i : ℚ)) - d)
  rw [q_sub,q_sub]
  unfold d
  linarith only [hh]

/-- The same finite set is carried by a rationally centred ellipsoid
of arbitrarily large radius. -/
theorem Form.large_rational (Q : Form) {c z : Vec ℝ} {R r : ℝ} {S : Finset (Vec ℤ)}
    (hc : ¬∃ b, Den c b) (he : Sites Q c R z r S) (hs : S.Nonempty) :
    ∃ (d : Vec ℚ) (T : ℝ), r ^ 2 < T ∧ Sites Q (embed d) T z r S := by
  obtain ⟨M,hM,hm⟩ := Q.metric
  obtain ⟨x,hx⟩ := hs
  obtain ⟨j,hj⟩ := retraction_at hc
  obtain ⟨n,hn⟩ := exists_nat_gt ((x j : ℝ) + M * r ^ 2)
  obtain ⟨L,hL,hj'⟩ := hj n
  let d : Vec ℚ := fun i => L (c i)
  let v := offset (embed d) x
  have hdist : M * r^2 < |v j| := by
    apply lt_of_lt_of_le _ (neg_le_abs _)
    change M * r^2 < -((x j : ℝ) - (L (c j) : ℝ))
    rw [hj',Rat.cast_natCast]
    linarith
  have hv : v ≠ 0 := by
    intro hz
    simp only [hz,Pi.zero_apply,abs_zero] at hdist
    exact (not_lt.mpr (show 0 ≤ M * r^2 by positivity)) hdist
  have ht := Q.q_pos hv
  let T := √(Q.q v)
  have ht' : Q.q v = T^2 := (Real.sq_sqrt ht.le).symm
  refine ⟨d,T,?_,?_⟩
  · have h₁ := (hm v T (Real.sqrt_pos.mpr ht) ht').1 j
    exact lt_of_mul_lt_mul_left (hdist.trans_le h₁) (by positivity)
  intro y hy
  exact ⟨(Q.retract_equal hL ((he y hy).1.trans (he x hx).1.symm)).trans ht',(he y hy).2⟩

end BeyondBox.SphereCaps
