module

public import BoxMoments.Clustered.Conclusion

/-!
# Descent of the leading displacement to a prescribed linear space

Use all the coordinates of the measured displacement together.
The leading vector over the original field respects any linear
condition on the extended vector.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Clustered BoxMoments.Dimension BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Contact

variable {k L J : Type*} [Field k] [Field L] [Fintype J] {D : Scale L}
  {f : k →+* L} {y : J → L} {u : ℝ}

def Leading (D : Scale L) (f : k →+* L) (y : J → L) (u : ℝ) (x : J → k) :=
  ∀ c : J → k, (∑ i, x i * c i) ≠ 0 → D.Exact (∑ i, y i * f (c i)) (-u)

theorem combination (w : (J → k) →ₗ[k] k) (x : J → k) :
    ∑ i, x i * w (Pi.single i 1) = w x := by
  have he (i) : x i * w (Pi.single i 1) = w (Pi.single i (x i)) := by
    rw [← smul_eq_mul,← map_smul]
    apply congrArg w
    funext j
    by_cases h : j = i <;> simp [h]
  simp_rw [he]
  rw [← map_sum,univ_sum_single]

theorem member {W : Submodule k (J → k)}
    (hy : OnLocus (W : Set (J → k)) f y) {x : J → k} (h : Leading D f y u x) :
    x ∈ W := by
  by_contra hx
  obtain ⟨w,hw,hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  let c (i) := w (Pi.single i 1)
  have he : D.Exact (∑ i, y i * f (c i)) (-u) :=
    h c (by rw [show ∑ i, x i * c i = w x from combination w x]; exact hw)
  apply he.nz
  let P := ∑ i, MvPolynomial.X i * MvPolynomial.C (c i)
  have hp : ∀ z ∈ (W : Set (J → k)), MvPolynomial.eval z P = 0 := by
    intro z hz
    have h0 : w z = 0 := by
      rw [← Submodule.mem_bot k,← hW]
      exact ⟨z,hz,rfl⟩
    simpa [P] using (show ∑ i, z i * c i = 0 from (combination w z).trans h0)
  simpa [P] using hy P hp

theorem descend [IsAlgClosed k] {W : Submodule k (J → k)}
    (hf : D.Constants f) (hy : OnLocus (W : Set (J → k)) f y)
    (hb : ∀ i, D.high (y i) (-u)) (he : ∃ i, D.Exact (y i) (-u)) :
    ∃ x ∈ W, x ≠ 0 ∧ Leading D f y u x := by
  obtain ⟨x,hx,ht⟩ := Clustered.leading hf hb he
  have hl : Leading D f y u x := by
    intro c hc
    simpa [linear_coeff] using ht (fun i => Polynomial.C (c i)) 0
      (by simpa [linear_coeff] using hc)
  exact ⟨x,member hy hl,hx,hl⟩

end BeyondBox.Contact
