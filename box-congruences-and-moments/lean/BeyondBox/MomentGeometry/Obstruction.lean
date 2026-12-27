module

public import BeyondBox.MomentGeometry.Pole
public import BeyondBox.MomentGeometry.Motion

/-!
# A path through independent coordinates gives a nonzero moving determinant
-/

@[expose] public section

noncomputable section

open Finset Polynomial Matrix BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.MomentGeometry

variable {t : ℕ} {ι L K : Type} [Fintype ι] [Field K] [CharZero K] [Field L]
  [Algebra K L] {u : ι → L} {k : Fin t → ℕ}

/-- Testing at the all-ones tuple proves each individual form is nonzero. -/
theorem sum_ne [Nonempty ι] (hu : AlgebraicIndependent K u) (n : ℕ) :
    (∑ i, u i ^ n) ≠ 0 := by
  let P := ∑ i : ι, (MvPolynomial.X i : MvPolynomial ι K) ^ n
  intro h
  have hz : MvPolynomial.aeval u P = 0 := by simp [P,h]
  have hp := (algebraicIndependent_iff.mp hu) P hz
  have h₁ := congrArg (MvPolynomial.eval (fun _ : ι => (1 : K))) hp
  simp [P,Fintype.card_ne_zero] at h₁

variable [CharZero L]

theorem generic (hG : GenericInput k) {x : Fin (∑ j, k j) → L}
    (hx : AlgebraicIndependent K x) (a : ℕ) :
    ¬ Motion k a univ x := by
  rintro ⟨f,_,he,hs,i,_,hi⟩
  let I := Fin (∑ j, k j)
  let : Nonempty I := ⟨i⟩
  choose D _ hD using fun j : I => partials hx (fun l => if l = j then 1 else 0)
  let A : Matrix I I L[X] := Matrix.of fun l j => vary (D j) (f l)
  have hA : A.det ≠ 0 := nonsingular fun l j =>
    (vary_at_zero _ _).trans ((congrArg (D j) (he l (mem_univ _))).trans (hD j l))
  let v : I → L[X] := fun l => (f l).derivative
  have hv : v ≠ 0 := fun h =>
    (leading (p := f i) (Nat.cast_ne_zero.mpr hi)).1 (congrFun h i)
  obtain ⟨r,hr⟩ := replace_column hA hv
  have hd : A.updateCol r v = ordinary (diff D r) f := by
    ext l j : 1
    by_cases h : j = r
    · rw [h,updateCol_self]
      exact (diff_self _ _ _).symm
    rw [updateCol_ne h]
    change vary _ _ = diff D r j _
    rw [diff,ite_eq_right h]
  have hf (j) : (∑ l, f l ^ k j) ≠ 0 := by
    rw [hs j]
    exact C_ne_zero.mpr (sum_ne hx _)
  have hz : (∏ j, ∑ l, f l ^ k j).natDegree = 0 := by
    simp_rw [hs, ← map_prod]
    rw [natDegree_C]
  rw [hd] at hr
  exact hr ((hG _ f hf).vanish hz D r)

/-- For a single degree the earlier Jacobian argument discharges the
geometric obstruction without any logarithmic resolution. -/
theorem single {n a : ℕ} (hn : 2 ≤ Fintype.card ι) (he : n = Fintype.card ι)
    (hu : AlgebraicIndependent K u) :
    ¬ Motion (fun _ : Fin 1 => n) a univ u := by
  rintro ⟨f,hf,h₀,hs,i,_,hi⟩
  have hd : (X ^ n : L[X]).natDegree = Fintype.card ι := by simp [he]
  refine Jacobian.generic hn hd (K := K) ?_ hu a
    ⟨f,∑ j, u j ^ n,fun j => hf j (mem_univ _),fun j => h₀ j (mem_univ _),?_,i,hi⟩
  · intro m
    rw [coeff_X_pow]
    split
    · exact ⟨1,map_one _⟩
    exact ⟨0,map_zero _⟩
  simpa only [pow_comp,X_comp] using hs 0

end BeyondBox.MomentGeometry
