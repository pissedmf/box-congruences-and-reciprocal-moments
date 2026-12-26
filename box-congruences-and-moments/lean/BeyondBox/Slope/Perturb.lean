module

public import BeyondBox.Slope.Fixed

/-!
# A strict supermodular perturbation

Adding a small positive multiple of rank squared makes a near maximizer
stable under the full group, without first taking a span of translates.
-/

@[expose] public section

noncomputable section

open Finset Module
open scoped Classical

namespace BeyondBox.Slope

variable {K I : Type*} [Field K] [Fintype I]

variable {G : Set (K ≃+* K)} {d : Space K I → ℝ}

def potential (d : Space K I → ℝ) (ε : ℝ) (U : Space K I) :=
  d U + ε * (finrank K U : ℝ)^2

structure Laws (G : Set (K ≃+* K)) (d : Space K I → ℝ) : Prop where
  supermodular : ∀ U V, d U + d V ≤ d (U ⊔ V) + d (U ⊓ V)
  invariant : ∀ σ ∈ G, ∀ U, d (conjugate σ U) = d U
  bounded : ∃ C, ∀ U, d U ≤ C

theorem split {a b n : ℕ} (he : a+b = n+n) (ha : n < a) :
    (n:ℝ)^2 + (n:ℝ)^2 + 2 ≤ (a:ℝ)^2 + (b:ℝ)^2 := by
  have h : (a:ℝ) + b = n + (n:ℝ) := by exact_mod_cast he
  have hl : (n:ℝ) + 1 ≤ a := by exact_mod_cast ha
  have hs : 1 ≤ ((a:ℝ)-n)^2 := one_le_pow₀ (by linarith)
  rw [show (b:ℝ) = 2*n-a by linarith]
  nlinarith

theorem increase (H : Laws G d) (U : Space K I) {σ : K ≃+* K} (hσ : σ ∈ G)
    (hn : ¬conjugate σ U ≤ U) {ε : ℝ} (he : 0 < ε) :
    2 * (potential d ε U + ε) ≤ potential d ε (U ⊔ conjugate σ U) +
      potential d ε (U ⊓ conjugate σ U) := by
  let V := conjugate σ U
  have hl : U < U ⊔ V := lt_of_le_of_ne le_sup_left (by
    intro h
    exact hn (sup_eq_left.mp h.symm))
  have hr := U.finrank_sup_add_finrank_inf_eq V
  rw [show finrank K V = finrank K U from rank_eq σ U] at hr
  have hs := mul_le_mul_of_nonneg_left (split hr (Submodule.finrank_lt_finrank_of_lt hl)) he.le
  have hd := H.supermodular U V
  rw [show d V = d U from H.invariant σ hσ U] at hd
  unfold potential
  change 2 * (d U + ε * (finrank K U:ℝ)^2 + ε) ≤
    (d (U ⊔ V) + ε * (finrank K ↥(U ⊔ V):ℝ)^2) + (d (U ⊓ V) + ε * (finrank K ↥(U ⊓ V):ℝ)^2)
  linarith only [hs,hd]

theorem square_bound (U : Space K I) : (finrank K U:ℝ)^2 ≤ (Fintype.card I:ℝ)^2 := by
  have h := U.finrank_le
  rw [finrank_pi] at h
  gcongr

end BeyondBox.Slope
