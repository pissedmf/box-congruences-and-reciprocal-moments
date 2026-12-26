module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

/-!
# Two-variable polarization inside a subspace

Only W+1 values of the parameter are needed.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Size

variable {k K L : Type*} [Field k] [Field K] [Field L] {r W : ℕ}

open Matrix

theorem extract {M : Type*} [AddCommGroup M] [Module k M] {n : ℕ}
    (S : Submodule k M) (a : Fin n → M) (u : Fin n → k) (hu : Function.Injective u)
    (h : ∀ j, ∑ i : Fin n, u j ^ i.val • a i ∈ S) (i : Fin n) : a i ∈ S := by
  let V := vandermonde u
  have he : V⁻¹ * V = 1 := V.nonsing_inv_mul (isUnit_iff_ne_zero.mpr
    (det_vandermonde_ne_zero_iff.mpr hu))
  have hh : ∑ j, V⁻¹ i j • ∑ t, V j t • a t ∈ S :=
    S.sum_mem fun j _ => S.smul_mem _ (h j)
  simp only [Finset.smul_sum,smul_smul] at hh
  rw [sum_comm] at hh
  simp_rw [← Finset.sum_smul,← Matrix.mul_apply,he,Matrix.one_apply] at hh
  simpa [ite_smul] using hh

variable [Algebra k L]

theorem mixed (S : Submodule k L) (x y : L)
    (v : Fin (W+1) → k) (hv : Function.Injective v)
    (h : ∀ j, (v j • y + x)^W ∈ S)
    (i : ℕ) (hi : i ≤ W) (hc : (W.choose i:k) ≠ 0) : x^(W-i) * y^i ∈ S := by
  let a (i : Fin (W+1)) := (W.choose i.val:k) • (x^(W-i.val) * y^i.val)
  have hh (j) : ∑ i, v j ^ (i:Fin (W+1)).val • a i ∈ S := by
    let f (i : ℕ) := (v j • y)^i * x^(W-i) * (W.choose i:L)
    have he := h j
    rw [add_pow] at he
    refine (show (∑ i, v j ^ (i:Fin (W+1)).val • a i) = ∑ i ∈ range (W+1), f i from ?_).symm ▸ he
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    simp only [a,f,Algebra.smul_def,map_natCast,map_pow]
    ring
  have hu := S.smul_mem (W.choose i:k)⁻¹ (extract S a v hv hh ⟨i,Nat.lt_succ_of_le hi⟩)
  simpa only [a,smul_smul,inv_mul_cancel₀ hc,one_smul] using hu

end BeyondBox.Size
