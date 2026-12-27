module

public import BeyondBox.CubicFourier.Cyclic
public import BeyondBox.CubicFourier.Inputs

/-!
# Separable box weights and affine substitutions in both period estimates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open SquareAlgebra

variable {p m N : ℕ} [Fact p.Prime] [NeZero N] {M L B : ℝ}
    {I J : Finset ℤ} {w v : ℤ → ℂ}

def tensor (w v : ℤ → ℂ) (x : Lattice) := w x.1 * v x.2

theorem affine_perm (m a : ZMod N) (hm : IsUnit m) :
    ∃ e : Equiv.Perm (ZMod N), ∀ x, e x = m * x + a := by
  have hi : Function.Injective (fun x => m * x + a) :=
    fun _ _ h => hm.mul_left_cancel (add_right_cancel h)
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi),fun _ => rfl⟩

theorem projected (I J : Finset ℤ) (w v : ℤ → ℂ) (a b : ℤ)
    {e f : Equiv.Perm (ZMod p)} (he : ∀ x, e x = m * x + a) (hf : ∀ x, f x = m * x + b) :
    Factors (I ×ˢ J) (tensor w v) (fun x => red ((affineSite p m a b).atPoint x))
      (circle p I w ∘ e.symm) (circle p J v ∘ f.symm) := by
  intro t
  simp only [sum_product, Function.comp_apply, circle, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : red ((affineSite p m a b).atPoint (i,j)) = (e i,f j) := by
    simp [red, affineSite, Site.atPoint, place, he, hf]
  simp only [h, Prod.ext_iff, Equiv.eq_symm_apply, tensor]
  split_ifs <;> simp_all

theorem projected_mass (hw : Control I w L B) (hv : Control J v L B) (hb : 0 ≤ B)
    (hc : 2 * B ≤ M) (hl : (p : ℝ) ≤ L) (hm : p.Coprime m) (a b : ℤ) :
    ∃ r s μ, Factors (I ×ˢ J) (tensor w v) (fun x => red ((affineSite p m a b).atPoint x)) r s ∧
      PeriodMass r s μ L M := by
  have hm' : IsUnit (m : ZMod p) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp hm
  obtain ⟨e,he⟩ := affine_perm _ a hm'
  obtain ⟨f,hf⟩ := affine_perm _ b hm'
  have h := balanced _ _ hb hl hw.size_circle hw.first_circle hv.size_circle hv.first_circle
  have hle := mul_le_mul_of_nonneg_right hc ((Nat.cast_nonneg p).trans hl)
  refine ⟨_,_,_,projected I J w v a b he hf,?_,?_,h.mean.trans hle,fun y => (h.error _).trans hc⟩
  · exact (Equiv.sum_comp e.symm (fun z => ‖circle p I w z‖)).trans_le (h.total.trans hle)
  · exact fun x => (h.row _).trans hle

theorem circle_transform (I : Finset ℤ) (w : ℤ → ℂ) (k : ZMod N) :
    transform (circle N I w) k = ∑ n ∈ I, w n * ZMod.stdAddChar ((n : ZMod N) * k) := by
  unfold transform circle
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem tensor_transform (I J : Finset ℤ) (w v : ℤ → ℂ) (a b : ℤ) (m : ℕ)
    (ℓ : Plane (p ^ 2)) :
    ‖wt (I ×ˢ J) (tensor w v) (affineSite p m a b).atPoint ℓ‖ =
      ‖transform (circle (p ^ 2) I w) (-(m : ZMod (p ^ 2)) * ℓ.1)‖ *
      ‖transform (circle (p ^ 2) J v) (-(m : ZMod (p ^ 2)) * ℓ.2)‖ := by
  let z : ZMod (p ^ 2) := -(a * ℓ.1 + b * ℓ.2)
  have eq (i j : ℤ) :
      -pairing ((affineSite p m a b).atPoint (i,j)) ℓ =
        z + (i * (-(m : ZMod (p ^ 2)) * ℓ.1) + j * (-(m : ZMod (p ^ 2)) * ℓ.2)) := by
    simp only [affineSite, Site.atPoint, place, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Prod.fst_add, Prod.snd_add, pairing, z]
    ring
  rw [← norm_mul, circle_transform, circle_transform, ← one_mul (‖_ * _‖),
    ← show ‖ZMod.stdAddChar z‖ = 1 by simp [ZMod.stdAddChar_apply], ← norm_mul]
  congr 1
  rw [wt, sum_product, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [eq, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, tensor]
  ring

theorem transformed_mass (hw : Control I w L B) (hv : Control J v L B)
    (hb : 0 ≤ B) (hc : 16 * (4 * B) ^ 2 ≤ M)
    (hl : (p : ℝ) ≤ L) (hu : L ≤ (p : ℝ) ^ 2) (hm : p.Coprime m) (a b : ℤ) :
    SmoothMass (I ×ˢ J) (tensor w v) (affineSite p m a b).atPoint (L ^ 2) M := by
  have hL : 0 < L := lt_of_lt_of_le (by exact_mod_cast (Fact.out : p.Prime).pos) hl
  have hm' : IsUnit (-(m : ZMod (p ^ 2))) := by
    have he : IsUnit (m : ZMod (p ^ 2)) := by
      rw [← ZMod.coe_unitOfCoprime _ (hm.symm.pow_right 2)]
      exact Units.isUnit _
    exact he.neg
  let F := profile_of_differences _ _ hm' hL hw.size_circle (hw.second_circle hL.le)
  let G := profile_of_differences _ _ hm' hL hv.size_circle (hv.second_circle hL.le)
  have h := smooth_mass hL (by positivity) hl hu F G (tensor_transform I J w v a b m)
  exact ⟨h.total.trans (mul_le_mul_of_nonneg_right hc (by positivity)),
    fun y => (h.residue y).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩

theorem corr_tensor (w v : ℤ → ℂ) (a b : Lattice) :
    corr (tensor w v) a b = tensor (corr w a.1 b.1) (corr v a.2 b.2) := by
  funext x
  simp only [corr, tensor, Prod.fst_add, Prod.snd_add, map_mul]
  ring

def Controlled (I : Finset ℤ) (w : ℤ → ℂ) (L B : ℝ) : Prop :=
  ∀ a b u v : ℤ, 0 ≤ a → 0 ≤ b → 0 ≤ u → 0 ≤ v → (a : ℝ) ≤ L → (b : ℝ) ≤ L →
    (u : ℝ) ≤ L → (v : ℝ) ≤ L → Control I (corr (corr w a b) u v) L B

theorem period_weights (hw : Controlled I w L B) (hv : Controlled J v L B)
    (hb : 0 ≤ B) (hc : 2 * B ≤ M) (hl : (p : ℝ) ≤ L) (hm : p.Coprime m) (a b : ℤ) :
    PeriodWeights (I ×ˢ J) (tensor w v) L M (affineSite p m a b) := by
  intro x hx y hy u hu z hz
  rw [corr_tensor, corr_tensor]
  exact projected_mass
    (hw _ _ _ _ hx.1 hy.1 hu.1 hz.1 hx.2.2.1 hy.2.2.1 hu.2.2.1 hz.2.2.1)
    (hv _ _ _ _ hx.2.1 hy.2.1 hu.2.1 hz.2.1 hx.2.2.2 hy.2.2.2 hu.2.2.2 hz.2.2.2)
    hb hc hl hm a b

theorem square_weights (hw : Controlled I w L B) (hv : Controlled J v L B)
    (hb : 0 ≤ B) (hc : 16 * (4 * B) ^ 2 ≤ M)
    (hl : (p : ℝ) ≤ L) (hu : L ≤ (p : ℝ) ^ 2) (hm : p.Coprime m) (a b : ℤ) :
    SquareWeights (I ×ˢ J) (tensor w v) L M (affineSite p m a b) := by
  intro x hx y hy u ht z hz
  rw [corr_tensor, corr_tensor]
  exact transformed_mass
    (hw _ _ _ _ hx.1 hy.1 ht.1 hz.1 hx.2.2.1 hy.2.2.1 ht.2.2.1 hz.2.2.1)
    (hv _ _ _ _ hx.2.1 hy.2.1 ht.2.1 hz.2.1 hx.2.2.2 hy.2.2.2 ht.2.2.2 hz.2.2.2)
    hb hc hl hu hm a b

end BeyondBox.CubicFourier
