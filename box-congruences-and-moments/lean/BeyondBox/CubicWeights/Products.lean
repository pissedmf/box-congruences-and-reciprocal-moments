module

public import BeyondBox.CubicWeights.Hinge

/-!
# Discrete Leibniz bounds for products of translated factors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicWeights

open CubicFourier
open scoped ComplexConjugate

structure Smooth (L D : ℝ) (w : ℤ → ℂ) : Prop where
  size : ∀ n, ‖w n‖ ≤ 1
  step : ∀ n, ‖backward w n‖ * L ≤ D
  variation : ∀ S : Finset ℤ, (#S : ℝ) ≤ 24 * L →
    (∑ n ∈ S, ‖backward (backward w) n‖) * L ≤ D

def cost (D : ℝ) := 2 * D + 48 * D ^ 2

variable {L D r : ℝ} {w v : ℤ → ℂ}

theorem cost_nonneg (h : 0 ≤ D) : 0 ≤ cost D := by unfold cost; positivity

theorem seq_smooth (hr : 0 < r) (hl : 0 < L) (A : ℝ) : Smooth L (8/r) (seq A L r) :=
  ⟨seq_le hr hl A,fun n => (first_bound hr hl A n).trans
    (div_le_div_of_nonneg_right (by norm_num) hr.le),fun S _ => second_bound hr hl A S⟩

theorem Smooth.shift (h : Smooth L D w) (a : ℤ) : Smooth L D (fun n => w (n+a)) := by
  have e (g : ℤ → ℂ) : backward (fun n => g (n+a)) = fun n => backward g (n+a) := by
    funext n
    rw [backward, backward,show n - 1 + a = n + a - 1 by omega]
  refine ⟨fun n => h.size _,?_,?_⟩
  · rw [e]
    exact fun n => h.step _
  · rw [e,e]
    intro S hs
    have hi : Function.Injective (fun x : ℤ => x+a) := fun _ _ e => add_right_cancel e
    have h' := h.variation (S.image (fun n => n+a)) (by rwa [card_image_of_injective _ hi])
    rwa [sum_image hi.injOn] at h'

theorem Smooth.conjugate (h : Smooth L D w) : Smooth L D (fun n => conj (w n)) := by
  have e (g : ℤ → ℂ) : backward (fun n => conj (g n)) = fun n => conj (backward g n) := by
    funext n
    rw [backward,backward,map_sub]
  refine ⟨fun n => by rw [Complex.norm_conj]; exact h.size _,?_,?_⟩
  · simp only [e,Complex.norm_conj]
    exact h.step
  · simp only [e,Complex.norm_conj]
    exact h.variation

theorem first_product (hw : Smooth L D w) (hv : Smooth L D v) (hl : 0 < L) (n : ℤ) :
    ‖backward (fun n => w n * v n) n‖ * L ≤ cost D := by
  have e : backward (fun n => w n * v n) n =
      backward w n * v (n-1) + w n * backward v n := by
    unfold backward
    ring
  rw [e]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hl.le).trans ?_
  rw [norm_mul,norm_mul,add_mul]
  have h₁ := mul_le_mul_of_nonneg_left (hv.size (n-1)) (norm_nonneg (backward w n))
  have h₂ := mul_le_mul_of_nonneg_right (hw.size n) (norm_nonneg (backward v n))
  refine (add_le_add (mul_le_mul_of_nonneg_right h₁ hl.le)
    (mul_le_mul_of_nonneg_right h₂ hl.le)).trans ?_
  rw [mul_one,one_mul]
  unfold cost
  linarith [hw.step n,hv.step n,sq_nonneg D]

theorem second_product (hw : Smooth L D w) (hv : Smooth L D v) (hl : 0 < L)
    (hd : 0 ≤ D) (n : ℤ) :
    ‖backward (backward (fun n => w n * v n)) n‖ ≤
      ‖backward (backward w) n‖ + ‖backward (backward v) n‖ + 2 * (D/L) ^ 2 := by
  have e : backward (backward (fun n => w n * v n)) n =
      (backward (backward w) n * v (n-1-1) + w n * backward (backward v) n) +
      2 * (backward w n * backward v (n-1)) := by
    unfold backward
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · rw [norm_mul,norm_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_left (hv.size _) (norm_nonneg _)).trans_eq (mul_one _))
      ((mul_le_mul_of_nonneg_right (hw.size _) (norm_nonneg _)).trans_eq (one_mul _))
  · rw [norm_mul,norm_mul,Complex.norm_ofNat,sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ((le_div_iff₀ hl).mpr (hw.step _))
      ((le_div_iff₀ hl).mpr (hv.step _)) (norm_nonneg _) (by positivity)) (by norm_num)

theorem Smooth.product (hw : Smooth L D w) (hv : Smooth L D v) (hl : 0 < L)
    (hd : 0 ≤ D) : Smooth L (cost D) (fun n => w n * v n) := by
  refine ⟨fun n => ?_,first_product hw hv hl,?_⟩
  · rw [norm_mul]
    exact (mul_le_mul (hw.size n) (hv.size n) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro S hs
    have e : (#S : ℝ) * (2 * (D/L)^2) * L ≤ 48 * D^2 := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity))
        hl.le).trans_eq ?_
      field_simp
      ring
    refine (mul_le_mul_of_nonneg_right
      (sum_le_sum (s := S) (fun n _ => second_product hw hv hl hd n)) hl.le).trans ?_
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,add_mul,add_mul,cost]
    linarith [hw.variation S hs,hv.variation S hs]

theorem Smooth.corr (hw : Smooth L D w) (hl : 0 < L) (hd : 0 ≤ D) (a b : ℤ) :
    Smooth L (cost D) (CubicFourier.corr w a b) :=
  (hw.shift a).product (hw.shift b).conjugate hl hd

theorem size_enlarged (S : Finset ℤ) : (#(enlarged S) : ℝ) ≤ 2 * #S := by
  have e : #(enlarged S) ≤ 2 * #S :=
    (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans_eq (two_mul _).symm)
  exact_mod_cast e

def budget (D : ℝ) := 6 + 12 * D

theorem Smooth.control {S : Finset ℤ} (h : Smooth L D w) (hl : 0 < L) (hd : 0 ≤ D)
    (hs : (#S : ℝ) ≤ 6 * L) (hw : Supported S w) : Control S w L (budget D) := by
  have h₁ : (#(enlarged S) : ℝ) ≤ 12 * L := by linarith [size_enlarged S]
  have h₂ : (#(enlarged (enlarged S)) : ℝ) ≤ 24 * L := by linarith [size_enlarged (enlarged S)]
  refine ⟨hw,?_,?_,(h.variation _ h₂).trans (by unfold budget; linarith)⟩
  · refine (sum_le_sum (s := S) (fun n _ => h.size n)).trans ?_
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact hs.trans (mul_le_mul_of_nonneg_right (by unfold budget; linarith) hl.le)
  · refine (sum_le_sum (s := enlarged S) (fun n _ => (le_div_iff₀ hl).mpr (h.step n))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
    rw [show 12 * L * (D / L) = 12 * D by field_simp]
    unfold budget
    linarith

theorem vertical_control (hr : 0 < r) (hu : r ≤ 1) (hl : 1 ≤ L) (A : ℝ) :
    Control (block A L) (seq A L r) L (budget (8/r)) :=
  (seq_smooth hr (by linarith : 0 < L) A).control (by linarith) (by positivity)
    (block_size _ hl) (block_supported hr hu (by linarith))

theorem box_controlled (hr : 0 < r) (hu : r ≤ 1) (hl : 1 ≤ L) (A : ℝ) :
    Controlled (block A L) (seq A L r) L (budget (cost (cost (8/r)))) := by
  have hl' : 0 < L := by linarith
  have hd : 0 ≤ 8 / r := by positivity
  intro a b u v ha _ h₁ _ ha' _ h₁' _
  exact (((seq_smooth hr hl' A).corr hl' hd a b).corr hl' (cost_nonneg hd) u v).control
    hl' (cost_nonneg (cost_nonneg hd)) (block_size _ hl)
    (block_corr hr hu hl' ha h₁ ha' h₁')

end BeyondBox.CubicWeights
