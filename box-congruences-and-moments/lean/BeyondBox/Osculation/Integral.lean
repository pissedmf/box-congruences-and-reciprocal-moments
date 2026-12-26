module

public import BeyondBox.Osculation.Tests
public import BeyondBox.Discs.Limit
public import BoxMoments.Scaling.Residue

/-!
# Simultaneously normalizing the two polynomials
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Generic
open scoped Classical

namespace BeyondBox.Osculation

variable {F : Type} [Field F] {D : Scale F} {K : ℕ}
  {γ : Fin 2 → ℝ} {u : Fin 2 → F[X]} {t : F} {β : ℝ}

def Bounded (D : Scale F) (u : Fin 2 → F[X]) (γ : Fin 2 → ℝ) : Prop :=
  ∀ i n, (u i).coeff n ≠ 0 → ∃ v : ℝ, 0 ≤ v ∧ v ≤ γ i ∧ D.Exact ((u i).coeff n) v

structure Frame (D : Scale F) (u : Fin 2 → F[X]) where
  t : F
  β : ℝ
  rate : 0 ≤ β
  exact : D.Exact t (-β)
  f : Fin 2 → Polynomial D.ring
  image : ∀ i, (f i).map D.ring.subtype = (u i).comp (C t * X)
  live : ∃ i n, (f i).coeff (n+1) = 1

theorem frame [IsAlgClosed F] (h : Bounded D u γ) (hd : ∀ i, (u i).natDegree ≤ K)
    (hn : ¬∀ i, (u i).natDegree = 0) : Nonempty (Frame D u) := by
  let a (j : Fin 2 × Fin K) := (u j.1).coeff (j.2.val+1)
  obtain ⟨t,ht,j,hj⟩ := Systems.scale D.ring a (Systems.slots_nonzero u hd hn)
  obtain ⟨v,hv,_,he⟩ := h _ _ (left_ne_zero_of_mul_eq_one hj)
  have hp : 0 < (j.2.val+1:ℝ) := by positivity
  let β := v / (j.2.val+1)
  have hex : D.Exact t (-β) := by
    apply Scale.Exact.root (j.2.val+1) (Nat.succ_pos _)
    rw [Nat.cast_add,Nat.cast_one,mul_neg,show (j.2.val+1:ℝ) * β = v by
      exact mul_div_cancel₀ _ hp.ne']
    rw [← inv_eq_of_mul_eq_one_right hj]
    exact he.inv
  have lift (i : Fin 2) : ∃ f : Polynomial D.ring, f.map D.ring.subtype =
      (u i).comp (C t * X) := by
    rw [← mem_lifts,lifts_iff_coeff_lifts]
    intro n
    rw [comp_C_mul_X_coeff]
    refine ⟨⟨_,?_⟩,rfl⟩
    change (u i).coeff n * t ^ n ∈ D.ring
    cases n with
    | zero =>
      rw [pow_zero,mul_one]
      by_cases hz : (u i).coeff 0 = 0
      · rw [hz]; exact zero_mem _
      obtain ⟨v,hv,_,he⟩ := h i 0 hz
      exact (D.integral _).mp (he.iff.mpr hv)
    | succ n =>
      by_cases hk : n < K
      · exact ht (i,⟨n,hk⟩)
      rw [coeff_eq_zero_of_natDegree_lt ((hd i).trans_lt (by omega)),zero_mul]
      exact zero_mem _
  choose f hf using lift
  refine ⟨t,β,div_nonneg hv hp.le,hex,f,hf,j.1,j.2.val,?_⟩
  apply D.ring.subtype_injective
  rw [← coeff_map,hf,comp_C_mul_X_coeff,map_one]
  exact hj

end BeyondBox.Osculation
