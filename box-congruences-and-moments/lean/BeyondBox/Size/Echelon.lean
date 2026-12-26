module

public import BeyondBox.Size.Curve

/-!
# An echelon family from an arbitrary independent family of polynomials
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Size

variable {k K L : Type*} [Field k] [Field K] [Field L] {r W : ℕ}

theorem echelon (r : ℕ) {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M]
    (f : M →ₗ[K] K[X]) (hf : Function.Injective f) (hr : r ≤ Module.finrank K M) :
    ∃ a : Fin r → M, (∀ i, f (a i) ≠ 0) ∧ StrictMono (fun i => (f (a i)).natDegree) := by
  induction r generalizing M with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ r ih =>
    let _ := Module.finrank_pos_iff.mp (lt_of_lt_of_le (Nat.succ_pos _) hr)
    have ex : ∃ d : ℕ, ∃ x : M, f x ≠ 0 ∧ (f x).natDegree = d := by
      obtain ⟨v,hv⟩ := exists_ne (0:M)
      exact ⟨_,v,fun h => hv (hf (h.trans (map_zero f).symm)),rfl⟩
    let d := Nat.find ex
    obtain ⟨x,hx,hxd⟩ := Nat.find_spec ex
    let g := (lcoeff K d).comp f
    have hk : r ≤ Module.finrank K g.ker := by
      have he := g.finrank_range_add_finrank_ker
      have hl := g.range.finrank_le
      rw [Module.finrank_self] at hl
      omega
    obtain ⟨a,ha,he⟩ := ih (f.comp g.ker.subtype) (hf.comp g.ker.subtype_injective) hk
    have hd (i) : (f x).natDegree < (f (a i)).natDegree := by
      rw [hxd]
      have he₁ : d ≤ (f (a i)).natDegree := Nat.find_min' ex ⟨_,ha i,rfl⟩
      apply lt_of_le_of_ne he₁
      intro he₂
      have hz : (f (a i)).coeff d = 0 := (a i).property
      rw [he₂] at hz
      exact leadingCoeff_ne_zero.mpr (show f (a i) ≠ 0 from ha i) hz
    refine ⟨Fin.cons (α := fun _ => M) x (fun i => (a i : M)),?_,?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact hx
      | succ i => simpa only [Fin.cons_succ] using (show f (a i) ≠ 0 from ha i)
    intro i j hij
    induction j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j =>
      induction i using Fin.cases with
      | zero => simpa only [Fin.cons_zero,Fin.cons_succ] using hd j
      | succ i =>
        simp only [Fin.cons_succ]
        exact he (Fin.succ_lt_succ_iff.mp hij)

end BeyondBox.Size
