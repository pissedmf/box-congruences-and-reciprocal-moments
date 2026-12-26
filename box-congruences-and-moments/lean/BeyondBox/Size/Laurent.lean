module

public import BeyondBox.Size.Field
public import Mathlib.Data.Int.Interval

/-!
# Laurent windows for the representatives
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Size

variable {k K L : Type*} [Field k] [Field K] [Field L] {r W : ℕ}

variable (A : Subfield K) (z : K) (l u : ℕ)

def band (a : ℕ) := Finset.Icc (-(a:ℤ) * l) (a * (u:ℤ))

def space (a : ℕ) : Submodule A K :=
  Submodule.span A (Set.range fun i : band l u a => z ^ (i.val:ℤ))

instance finite (a : ℕ) : Module.Finite A (space A z l u a) := by
  exact Module.Finite.span_of_finite _ (Set.finite_range _)

theorem capacity (a : ℕ) : Module.finrank A (space A z l u a) ≤ a*(l+u)+1 := by
  have h := finrank_range_le_card (R := A) (fun i : band l u a => z ^ (i.val:ℤ))
  rw [Fintype.card_coe,band,Int.card_Icc] at h
  refine h.trans_eq ?_
  rw [show (a:ℤ)*u + 1 - (-(a:ℤ))*l = ((a*(l+u)+1:ℕ):ℤ) by push_cast;ring,
    Int.toNat_natCast]

theorem space_le {a b : ℕ} (hab : a ≤ b) : space A z l u a ≤ space A z l u b := by
  apply Submodule.span_mono
  rintro _ ⟨⟨i,hi⟩,rfl⟩
  rw [band,mem_Icc] at hi
  refine ⟨⟨i,mem_Icc.mpr ⟨le_trans ?_ hi.1,le_trans hi.2 ?_⟩⟩,rfl⟩
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact neg_le_neg (by exact_mod_cast hab)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (by positivity)

theorem one (a : ℕ) : 1 ∈ space A z l u a := by
  apply Submodule.subset_span
  have hh : (0:ℤ) ∈ band l u a := by
    rw [band,mem_Icc,neg_mul]
    exact ⟨neg_nonpos.mpr (by positivity),by positivity⟩
  exact ⟨⟨0,hh⟩,zpow_zero z⟩

variable {A z l u} {a b : ℕ} {x y : K}

theorem product (hz : z ≠ 0) (hx : x ∈ space A z l u a) (hy : y ∈ space A z l u b) :
    x*y ∈ space A z l u (a+b) := by
  let S := space A z l u (a+b)
  refine Submodule.span_induction₂ (p := fun x y _ _ => x*y ∈ S) ?_
    (fun _ _ => by rw [zero_mul]; exact S.zero_mem)
    (fun _ _ => by rw [mul_zero]; exact S.zero_mem)
    (fun _ _ _ _ _ _ h g => by rw [add_mul]; exact S.add_mem h g)
    (fun _ _ _ _ _ _ h g => by rw [mul_add]; exact S.add_mem h g)
    (fun c _ _ _ _ h => by rw [smul_mul_assoc]; exact S.smul_mem c h)
    (fun c _ _ _ _ h => by rw [mul_smul_comm]; exact S.smul_mem c h) hx hy
  rintro _ _ ⟨⟨i,hi⟩,rfl⟩ ⟨⟨j,hj⟩,rfl⟩
  rw [band,mem_Icc] at hi hj
  apply Submodule.subset_span
  have he : i+j ∈ band l u (a+b) := by
    rw [band,mem_Icc,Nat.cast_add,neg_add,add_mul,add_mul]
    exact ⟨add_le_add hi.1 hj.1,add_le_add hi.2 hj.2⟩
  exact ⟨⟨_,he⟩,zpow_add₀ hz _ _⟩

end BeyondBox.Size
