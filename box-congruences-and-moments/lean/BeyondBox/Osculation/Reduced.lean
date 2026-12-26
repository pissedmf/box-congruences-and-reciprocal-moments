module

public import BeyondBox.Osculation.Integral

/-!
# The residual degree budget counts only surviving powers
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Generic
open scoped Classical

namespace BeyondBox.Osculation

variable {F : Type} [Field F] {D : Scale F} {K : ℕ}
  {γ : Fin 2 → ℝ} {u : Fin 2 → F[X]} {t : F} {β : ℝ}

namespace Frame

variable (A : Frame D u)

def pair := push D.red A.f

def deg (i : Fin 2) := (A.pair i).natDegree

theorem moves : ∃ i, (A.pair i).natDegree ≠ 0 := by
  obtain ⟨i,n,h⟩ := A.live
  refine ⟨i,fun he => ?_⟩
  have hh := coeff_eq_zero_of_natDegree_lt (show (A.pair i).natDegree < n+1 by omega)
  rw [pair,push,coeff_map,h,map_one] at hh
  exact one_ne_zero hh

theorem degree (hd : ∀ i, (u i).natDegree ≤ K) (i : Fin 2) : A.deg i ≤ K := by
  refine natDegree_map_le.trans (natDegree_le_iff_coeff_eq_zero.mpr ?_)
  intro n hn
  apply D.ring.subtype_injective
  rw [← coeff_map,A.image,comp_C_mul_X_coeff,coeff_eq_zero_of_natDegree_lt
    ((hd i).trans_lt hn),zero_mul,map_zero]

theorem price (hb : Bounded D u γ) (hγ : ∀ i, 0 ≤ γ i) (i : Fin 2) :
    (A.deg i : ℝ) * A.β ≤ γ i := by
  by_cases hz : A.deg i = 0
  · rw [hz,Nat.cast_zero,zero_mul]
    exact hγ i
  have ht : (A.pair i).coeff (A.deg i) ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hz))
  rw [pair,push,coeff_map,D.unit_iff] at ht
  change D.Exact (D.ring.subtype ((A.f i).coeff (A.deg i))) 0 at ht
  rw [← coeff_map,A.image,comp_C_mul_X_coeff] at ht
  obtain ⟨v,_,hv,he⟩ := hb i _ (left_ne_zero_of_mul ht.nz)
  have h₁ := (he.mul (A.exact.pow (A.deg i))).bound ht.high
  linarith

theorem start (z : Fin 2 → D.ring) (h₀ : ∀ i, (u i).eval 0 = z i) (i : Fin 2) :
    (A.pair i).eval 0 = D.red (z i) := by
  rw [← coeff_zero_eq_eval_zero,pair,push,coeff_map]
  apply congrArg D.red
  apply D.ring.subtype_injective
  rw [← coeff_map,A.image,comp_C_mul_X_coeff,coeff_zero_eq_eval_zero,h₀,pow_zero,mul_one]
  rfl

end Frame

end BeyondBox.Osculation
