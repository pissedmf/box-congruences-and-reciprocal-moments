module

public import BeyondBox.PlaneDeformation.Frozen
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Descent of the marked coefficient test after extending scalars
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.PlaneDeformation
open scoped Classical

namespace BeyondBox.PlaneGlobal

variable {k K L : Type} [Field k] [CommRing K] [CommRing L] {n : ℕ}

def read (φ : k →+* K) (f : (Fin n → k) →ₗ[k] k) (x : Fin n → K) :=
  ∑ i, φ (f (Pi.single i 1)) * x i

theorem read_id (f : (Fin n → k) →ₗ[k] k) (x : Fin n → k) :
    read (RingHom.id k) f x = f x := by
  have h : (∑ i, x i • (Pi.single i 1 : Fin n → k)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv => rhs; rw [← h,map_sum]
  simp only [read,map_smul,smul_eq_mul,RingHom.id_apply,mul_comm]

theorem read_mul (φ : k →+* K) (f : (Fin n → k) →ₗ[k] k) (x : Fin n → K)
    (a : K) : read φ f (fun i => a*x i) = a*read φ f x := by
  rw [read,read,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem map_read (φ : k →+* K) (ψ : K →+* L) (f : (Fin n → k) →ₗ[k] k)
    (x : Fin n → K) : ψ (read φ f x) = read (ψ.comp φ) f (ψ ∘ x) := by
  simp only [read,map_sum,map_mul,RingHom.comp_apply,Function.comp_apply]

theorem read_zero (φ : k →+* K) (f : (Fin n → k) →ₗ[k] k) (x : Fin n → K)
    (h : ∀ i, x i = 0) : read φ f x = 0 := by
  simp [read,h]

variable {γ : Fin 2 → ℝ} {δ : ℝ} (T : Frozen k (Fin 2) γ δ)

theorem descend {F : Type} [Field F] (φ : k →+* F) (i : Fin 2)
    (x : Fin (T.d i) → F)
    (h : ∀ c a, T.l c ≤ a → (a:ℝ) < γ i * T.m c →
      read φ (T.table c i a) x = 0) (j : Fin (T.d i)) : x j = 0 := by
  let := φ.toAlgebra
  by_contra hn
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero k hn
  apply hg
  have hz : g ∘ x = 0 := by
    apply T.rank i
    intro c a ha hb
    have he := congrArg g (h c a ha hb)
    rw [read,map_sum,map_zero] at he
    rw [← read_id]
    apply Eq.trans _ he
    refine sum_congr rfl fun u _ => ?_
    change T.table c i a (Pi.single u 1) • g (x u) =
      g (algebraMap k F (T.table c i a (Pi.single u 1)) * x u)
    rw [← Algebra.smul_def,map_smul]
  exact congrFun hz j

end BeyondBox.PlaneGlobal
