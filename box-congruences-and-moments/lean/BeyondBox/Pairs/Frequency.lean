module

public import BeyondBox.Pairs.Nested

/-!
# Integer frequencies and their linear measurements
-/

@[expose] public section

noncomputable section

open Finset Module
open scoped Classical

namespace BeyondBox.Pairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Real

def test (k : ι → ℤ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, v i * (k i : ℝ)
  map_add' v w := by simp [add_mul,sum_add_distrib]
  map_smul' a v := by simp [mul_sum,mul_assoc]

theorem measure_integer (k : ι → ℤ) (s : Finset ι) :
    ∃ a : ℤ, (a:ℝ) = test k (sign s) := by
  refine ⟨∑ i, (if i ∈ s then 1 else -1) * k i,?_⟩
  simp only [test,LinearMap.coe_mk,AddHom.coe_mk,sign,Int.cast_sum,Int.cast_mul,
    Int.cast_ite,Int.cast_one,Int.cast_neg]

theorem cube_axis (k : ι → ℤ) (i) : test k (Pi.basisFun ℝ ι i) = (k i:ℝ) := by
  rw [Pi.basisFun_apply]
  exact single_dotProduct _ _ _ |>.trans (one_mul _)

theorem all (s : Finset (ι → ℤ)) :
    (profiles s test ⊤).card = s.card := by
  rw [profiles,card_image_of_injective]
  intro k l h
  funext i
  apply Int.cast_injective (α := ℝ)
  rw [← cube_axis k i,← cube_axis l i]
  exact DFunLike.congr_fun h ⟨_,Submodule.mem_top⟩

theorem interval {α : Type*} {s : Finset α} (f : α → ℝ) {H : ℝ} (hh : 1 ≤ H)
    (h : ∀ x ∈ s, ∃ n : ℤ, (n:ℝ) = f x) (hb : ∀ x ∈ s, |f x| ≤ 2*H) :
    ((s.image f).card:ℝ) ≤ 5*H := by
  have h₀ : 0 ≤ ⌊2*H⌋ := Int.floor_nonneg.mpr (by linarith)
  let I := Icc (-⌊2*H⌋) ⌊2*H⌋
  have hi : s.image f ⊆ I.image (fun x : ℤ => (x:ℝ)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨n,hn⟩ := h x hx
    have h₁ := hb x hx
    rw [← hn,← Int.cast_abs] at h₁
    exact mem_image.mpr ⟨n,mem_Icc.mpr (abs_le.mp (Int.le_floor.mpr h₁)),hn⟩
  have hc : (I.card:ℝ) = ⌊2*H⌋ + 1 - (-⌊2*H⌋:ℝ) := by
    exact_mod_cast Int.card_Icc_of_le _ _ (show -⌊2*H⌋ ≤ ⌊2*H⌋+1 by omega)
  exact (Nat.cast_le.mpr ((card_le_card hi).trans card_image_le)).trans (by
    rw [hc]
    linarith [Int.floor_le (2*H)])

end BeyondBox.Pairs
