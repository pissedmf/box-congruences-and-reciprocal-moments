module

public import BeyondBox.MovingSupports.Draws
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Sampling a nonzero determinant and extracting prime powers
-/

@[expose] public section


noncomputable section

open Finset Matrix
open scoped Classical BigOperators

namespace BeyondBox.MovingSupports

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I] [Nonempty A]

/-- Small mass on each proper rational hyperplane. -/
def SparseRows (v : A → I → ℤ) (δ : ℝ) : Prop :=
  ∀ L : (I → ℤ) →ₗ[ℤ] ℤ, L ≠ 0 → (𝔼 x, bit (L (v x) = 0)) ≤ δ

/-- Expose rows by replacing the corresponding row of the identity matrix.
At each step, provided the previous determinant is nonzero, its determinant
as a linear functional of the next row is nonzero as well. -/
theorem singular_mass {v : A → I → ℤ} {δ : ℝ} (hδ : 0 ≤ δ) (hv : SparseRows v δ) :
    (𝔼 t : I → A, bit ((Matrix.of fun i ↦ v (t i)).det = 0)) ≤ Fintype.card I * δ := by
  let M (s : Finset I) (t : I → A) : Matrix I I ℤ :=
    Matrix.of fun i ↦ if i ∈ s then v (t i) else (1 : Matrix I I ℤ) i
  have h (s : Finset I) :
      (𝔼 t : I → A, bit ((M s t).det = 0)) ≤ s.card * δ := by
    induction s using Finset.induction_on with
    | empty =>
      have he (t : I → A) : M ∅ t = 1 := by ext i j; simp [M]
      simp [he, bit]
    | @insert i s hi ih =>
      have hu (t : I → A) (x : A) :
          M (insert i s) (Function.update t i x) = (M s t).updateRow i (v x) := by
        ext j k
        by_cases hj : j = i
        · subst j; simp [M]
        simp [M,hj]
      have he (t : I → A) :
          (𝔼 x : A, bit ((M (insert i s) (Function.update t i x)).det = 0)) ≤
            bit ((M s t).det = 0) + δ := by
        simp_rw [hu]
        by_cases hz : (M s t).det = 0
        · rw [bit_of hz]
          exact (expect_le univ_nonempty (fun _ _ ↦ bit_le _)).trans (le_add_of_nonneg_right hδ)
        rw [bit_of_not hz,zero_add]
        let L : (I → ℤ) →ₗ[ℤ] ℤ := {
          toFun := fun u ↦ ((M s t).updateRow i u).det
          map_add' := fun u w ↦ det_updateRow_add _ _ u w
          map_smul' := fun c u ↦ det_updateRow_smul _ _ c u }
        refine hv L fun h0 ↦ hz ?_
        have hl := LinearMap.congr_fun h0 (M s t i)
        change ((M s t).updateRow i (M s t i)).det = 0 at hl
        rwa [updateRow_eq_self] at hl
      rw [← resample (fun t ↦ bit ((M (insert i s) t).det = 0)) i]
      refine (expect_le_expect (fun t _ ↦ he t)).trans ?_
      rw [expect_add_distrib,Fintype.expect_const,card_insert_of_notMem hi,
        Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add_left ih δ
  simpa [M] using h univ

/-- If each row of a specified set is a scalar multiple modulo p of
some row outside that set, the determinant gains one p per such row. -/
theorem repeated_dvd (p : ℕ) (s : Finset I) (M : Matrix I I ℤ)
    (h : ∀ i ∈ s, ∃ j ∉ s, ∃ (c : ℤ) (w : I → ℤ), M i + c • M j = (p : ℤ) • w) :
    (p : ℤ) ^ s.card ∣ M.det := by
  induction s using Finset.induction_on generalizing M with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨j,hj,c,w,hw⟩ := h i (mem_insert_self _ _)
    have hne : i ≠ j := fun e ↦ hj (e ▸ mem_insert_self i s)
    have hs : (p : ℤ) ^ s.card ∣ (M.updateRow i w).det := by
      refine ih _ fun k hk ↦ ?_
      obtain ⟨l,hl,a,u,hu⟩ := h k (mem_insert_of_mem hk)
      have hk' : k ≠ i := fun e ↦ hi (e ▸ hk)
      have hl' : l ≠ i ∧ l ∉ s := by simpa using hl
      exact ⟨l,hl'.2,a,u,by rw [updateRow_ne hk',updateRow_ne hl'.1]; exact hu⟩
    rw [card_insert_of_notMem hi, pow_succ', ← M.det_updateRow_add_smul_self hne c, hw,
      det_updateRow_smul]
    exact mul_dvd_mul_left _ hs

end BeyondBox.MovingSupports

end

/-!
## Determinant height and logarithmic prime costs
-/


noncomputable section

open Finset Matrix Real
open scoped Classical

namespace BeyondBox.MovingSupports

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The Leibniz expansion retains only the factorial prefactor. -/
theorem det_bound (M : Matrix I I ℤ) {H : ℝ}
    (h : ∀ i j, |(M i j : ℝ)| ≤ H) :
    |(M.det : ℝ)| ≤ Fintype.card (Equiv.Perm I) * H ^ Fintype.card I := by
  rw [det_apply,Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm I, H ^ Fintype.card I := by
      refine sum_le_sum fun σ _ ↦ ?_
      have hu : |((↑(Equiv.Perm.sign σ) : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hu|hu <;> simp [hu]
      rw [Units.smul_def, smul_eq_mul, Int.cast_mul, abs_mul, hu, one_mul, Int.cast_prod,
        abs_prod, ← card_univ, ← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ h _ _)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

/-- Pairwise coprime prime powers dividing an integer contribute at most
its logarithmic size. -/
theorem log_cost (P : Finset ℕ) (e : ℕ → ℕ) {a : ℤ} (ha : a ≠ 0)
    (hp : ∀ p ∈ P, Nat.Prime p) (hd : ∀ p ∈ P, (p : ℤ) ^ e p ∣ a) :
    (∑ p ∈ P, (e p : ℝ) * log p) ≤ log |(a : ℝ)| := by
  have hd' : (∏ p ∈ P, p ^ e p) ∣ a.natAbs := by
    induction P using Finset.induction_on with
    | empty => simp
    | @insert p P hmem ih =>
      rw [prod_insert hmem]
      have hp' := hp p (mem_insert_self _ _)
      have hP (q) (h : q ∈ P) := hp q (mem_insert_of_mem h)
      have hc : Nat.Coprime (p ^ e p) (∏ q ∈ P, q ^ e q) := by
        refine Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
        exact ((Nat.coprime_primes hp' (hP q hq)).mpr
          (fun h ↦ hmem (h ▸ hq))).pow _ _
      refine hc.mul_dvd_of_dvd_of_dvd ?_ (ih hP (fun q h ↦ hd q (mem_insert_of_mem h)))
      simpa using Int.natAbs_dvd_natAbs.mpr (hd p (mem_insert_self _ _))
  have hb := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hd'
  have hp' (p) (h : p ∈ P) : 0 < (p : ℝ) ^ e p := by
    have hz := (hp p h).pos
    positivity
  calc
    _ = log (∏ p ∈ P, (p : ℝ) ^ e p) := by
      rw [log_prod (fun p h ↦ (hp' p h).ne')]
      simp only [log_pow]
    _ ≤ _ := by
      apply log_le_log (prod_pos hp')
      have h := Nat.cast_le (α := ℝ) |>.mpr hb
      have he : (a.natAbs : ℝ) = |(a : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      simpa only [Nat.cast_prod,Nat.cast_pow,he] using h

end BeyondBox.MovingSupports

end
