module

public import BeyondBox.SupportModels.Base

/-!
# Testing the projective exterior norm against contractions
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

open Matrix Module

namespace Exterior

variable {D : Type*} [Fintype D] {d : ℕ}

def coord (x : Fin d → Space D) (u : Fin d → D) :=
  Matrix.of fun i j => x j (u i)

def read (x : Fin d → Space D) (f : Fin d → Space D →ₗ[ℝ] ℝ) :=
  Matrix.of fun i j => f i (x j)

theorem components (f : Space D →ₗ[ℝ] ℝ) (x : Space D) :
    f x = ∑ i, f (EuclideanSpace.basisFun D ℝ i) * x i := by
  let E := EuclideanSpace.basisFun D ℝ
  calc
    _ = f (∑ i, E.repr x i • E i) := congrArg f (E.sum_repr x).symm
    _ = _ := by simp only [map_sum,map_smul,E,EuclideanSpace.basisFun_repr,smul_eq_mul,mul_comm]

theorem expansion (x : Fin d → Space D) (f : Fin d → Space D →ₗ[ℝ] ℝ) :
    (read x f).det =
      ∑ u : Fin d → D, (∏ i, f i (EuclideanSpace.basisFun D ℝ (u i))) * (coord x u).det := by
  let E := EuclideanSpace.basisFun D ℝ
  let T := (Matrix.detRowAlternating : (Fin d → ℝ) [⋀^Fin d]→ₗ[ℝ] ℝ).toMultilinearMap
  let g (i : Fin d) (l : D) := f i (E l) • (fun j => x j l)
  have he : read x f = Matrix.of fun i => ∑ l, g i l := by
    ext i j
    simp only [read,of_apply,Finset.sum_apply,g,Pi.smul_apply,smul_eq_mul]
    exact components _ _
  rw [he]
  change T (fun i => ∑ l, g i l) = _
  rw [T.map_sum g]
  apply sum_congr rfl
  intro u _
  exact T.map_smul_univ (fun i => f i (E (u i))) (fun i j => x j (u i))

def factor (D : Type*) [Fintype D] (d : ℕ) : ℝ :=
  max 1 (Fintype.card (Fin d → D):ℝ)

def upper (D : Type*) [Fintype D] : ℝ :=
  ((Fintype.card D:ℝ)+1)^(Fintype.card D)

theorem factor_le (hd : d ≤ Fintype.card D) : factor D d ≤ upper D := by
  unfold factor upper
  have h : 1 ≤ (Fintype.card D:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  refine max_le (one_le_pow₀ h) ?_
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right one_pos.le) d).trans
    (pow_le_pow_right₀ h hd)

theorem bound (x : Fin d → Space D) (f : Fin d → Space D →ₗ[ℝ] ℝ)
    (hf : ∀ i z, |f i z| ≤ ‖z‖)
    {s a : ℝ} (hs : 0 ≤ s) (hx : ∀ u, |(coord x u).det * a| ≤ s) :
    |(read x f).det * a| ≤ factor D d * s := by
  rw [expansion,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (sum_le_sum (g := fun _ => s) ?_) ?_
  · intro u _
    rw [mul_assoc,abs_mul,Finset.abs_prod]
    have h : ∏ i, |f i (EuclideanSpace.basisFun D ℝ (u i))| ≤ 1 :=
      prod_le_one₀ (fun _ _ => abs_nonneg _)
        (fun i _ => (hf i _).trans_eq ((EuclideanSpace.basisFun D ℝ).norm_eq_one _))
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (hx u)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hs

end Exterior

end BeyondBox.SupportModels
