module

public import BeyondBox.Jacobian.Row

/-!
# An invertible Jacobian has room for a nonzero motion column

Cramer's rule produces an index at which the replacement remains
nonsingular over the polynomial ring's fraction field.
-/

@[expose] public section

noncomputable section

open Finset Polynomial Matrix
open scoped Classical

namespace BeyondBox.Jacobian

variable {ι F : Type*} [DecidableEq ι] [Fintype ι] [Field F]
  {A : Matrix ι ι F[X]} {a : ℕ} {i : ι}

theorem replace_column (h : A.det ≠ 0) {v : ι → F[X]} (hv : v ≠ 0) :
    ∃ r, (A.updateCol r v).det ≠ 0 := by
  by_contra! he
  have hz : A.cramer v = 0 := funext fun i => (cramer_apply A v i).trans (he i)
  have hh := A.mulVec_cramer v
  rw [hz, mulVec_zero] at hh
  exact (smul_ne_zero h hv) hh.symm

theorem nonsingular (h : ∀ i j, (A i j).eval 0 = if i = j then 1 else 0) : A.det ≠ 0 := by
  let f : F[X] →+* F := evalRingHom 0
  have he : f.mapMatrix A = 1 := by
    ext i j
    exact (h i j).trans (Matrix.one_apply.symm)
  intro h0
  have hx := f.map_det A
  rw [he, det_one, h0, map_zero] at hx
  exact zero_ne_one hx

theorem no_motion (ha : 0 < a) (hn : 2 ≤ Fintype.card ι)
    (hd : A.det ≠ 0) (hb : ∀ j k, (A j k).natDegree ≤ a)
    (v : ι → F[X]) (hv : (Fintype.card ι - 1) * a ≤ (v i).natDegree)
    (hw : ∀ k, (∑ j, v j * A j k).natDegree = 0)
    (m : ι → F[X]) (hc : ∀ j, (m j).natDegree < a) (hz : ∑ j, v j * m j = 0) :
    m = 0 := by
  by_contra hne
  obtain ⟨r,hr⟩ := replace_column hd hne
  refine obstruction ha hn hr ?_ (r := r) ?_ v hv ?_ ?_
  · intro j k
    by_cases he : k = r
    · rw [he, updateCol_self]; exact (hc _).le
    rw [updateCol_ne he]
    exact hb _ _
  · intro j
    rw [updateCol_self]
    exact hc _
  · intro k
    by_cases he : k = r
    · simp only [he,updateCol_self,hz,natDegree_zero]
    simp only [updateCol_ne he,hw]
  · simpa only [updateCol_self] using hz

end BeyondBox.Jacobian
