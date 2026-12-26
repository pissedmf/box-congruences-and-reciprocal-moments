module

public import BeyondBox.Mixed.Affine

/-!
# Weighted supports for rectangular systems

The weight allowed to a row need only dominate the weights of the
variables it actually uses.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.Mixed

open scoped Pointwise

variable {ι σ F L : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
  [Field F] [Field L] {M : Matrix σ ι F} {b : σ → F} {t : F}

def weight (θ : ι → ℝ) (e : ι → ℕ) := ∑ i, (e i : ℝ) * θ i

def Low (θ : ι → ℝ) (P : MvPolynomial ι F) (D : ℝ) :=
  ∀ m ∈ P.support, weight θ m ≤ D

def Rows (M : Matrix σ ι F) (θ : ι → ℝ) (g : σ → ℝ) :=
  (∀ i, 0 ≤ g i) ∧ ∀ i j, M i j ≠ 0 → θ j ≤ g i

variable {P Q : MvPolynomial ι F} {θ : ι → ℝ} {a b' : ℝ}

theorem Low.add (hp : Low θ P a) (hq : Low θ Q a) : Low θ (P+Q) a := by
  intro m hm
  exact (mem_union.mp (MvPolynomial.support_add hm)).elim (hp m) (hq m)

theorem Low.mul (hp : Low θ P a) (hq : Low θ Q b') : Low θ (P*Q) (a+b') := by
  intro m hm
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp (support_mul _ _ hm)
  simpa [weight,add_mul,sum_add_distrib] using add_le_add (hp x hx) (hq y hy)

omit [DecidableEq ι] in
theorem Low.weaken (hp : Low θ P a) (h : a ≤ b') : Low θ P b' :=
  fun m hm => (hp m hm).trans h

theorem low_C (c : F) (θ : ι → ℝ) : Low θ (C c) 0 := by
  intro m hm
  have he : m = 0 := by
    by_contra h
    exact mem_support_iff.mp hm (by simp [coeff_C,h])
  simp [he,weight]

omit [Fintype σ] in
theorem low_row {g : σ → ℝ} (hg : Rows M θ g) (b : σ → F) (i : σ) :
    Low θ (row M b i) (g i) := by
  have h (s : Finset ι) : Low θ (∑ j ∈ s, C (M i j) * X j) (g i) := by
    induction s using Finset.induction_on with
    | empty => simp [Low]
    | @insert j s hj ih =>
      rw [sum_insert hj]
      refine Low.add ?_ ih
      by_cases hz : M i j = 0
      · simp [hz,Low]
      have hx : Low θ (X j : MvPolynomial ι F) (g i) := by
        intro m hm
        rw [support_X,mem_singleton] at hm
        simpa [hm,weight,Finsupp.single_apply] using hg.2 i j hz
      simpa using (low_C (M i j) θ).mul hx
  exact ((low_C _ _).weaken (hg.1 i)).add (h univ)

theorem low_equation {g : σ → ℝ} (hg : Rows M θ g) (b : σ → F) (t : F) :
    Low θ (equation M b t) (∑ i, g i) := by
  have h (s : Finset σ) : Low θ (∏ i ∈ s, row M b i) (∑ i ∈ s, g i) := by
    induction s using Finset.induction_on with
    | empty => simpa using low_C (1 : F) θ
    | @insert i s hi ih =>
      rw [prod_insert hi,sum_insert hi]
      exact (low_row hg b i).mul ih
  intro m hm
  exact (mem_union.mp (support_sub _ _ _ hm)).elim (h univ m)
    ((low_C t θ).weaken (sum_nonneg (fun i _ => hg.1 i)) m)

end BeyondBox.Mixed
