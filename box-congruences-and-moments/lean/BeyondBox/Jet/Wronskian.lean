module

public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.Ring

/-!
# The Wronskian criterion over an arbitrary differential field

Normalize a null vector at a nonzero entry. Its coefficient derivative
annihilates one fewer row and has one fewer possible nonzero entry.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Classical

namespace BeyondBox.Jet

variable {F : Type*} [Field F] {m n : ℕ} {D B : Derivation ℤ F F}

def jet (D : Derivation ℤ F F) (n : ℕ) (x : F) := D^[n] x

@[simp] theorem base (D : Derivation ℤ F F) (x : F) : jet D 0 x = x := rfl

theorem step (D : Derivation ℤ F F) (i : ℕ) (x : F) :
    jet D (i+1) x = D (jet D i x) :=
  Function.iterate_succ_apply' D i x

def matrix (D : Derivation ℤ F F) (f : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => jet D i.val (f j)

def wronskian (D : Derivation ℤ F F) (f : Fin n → F) := (matrix D f).det

theorem shrink (D : Derivation ℤ F F) (f : Fin n → F) (S : Finset (Fin n))
    (c : Fin n → F) (hc : c ≠ 0) (hs : ∀ j, c j ≠ 0 → j ∈ S)
    (h : ∀ k < S.card, ∑ j, jet D k (f j) * c j = 0) :
    ∃ a : Fin n → F, a ≠ 0 ∧ (∀ j, D (a j) = 0) ∧ ∑ j, f j * a j = 0 := by
  induction S using Finset.strongInductionOn generalizing c with
  | _ S ih =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    have hi' : c i ≠ 0 := hi
    have hh := hs i hi'
    let a (j) := c j / c i
    have ha : a i = 1 := div_self hi'
    have hb (k : ℕ) (hk : k < S.card) : ∑ j, jet D k (f j) * a j = 0 := by
      simp only [a,div_eq_mul_inv,← mul_assoc,← sum_mul,h k hk,zero_mul]
    by_cases he : ∀ j, D (a j) = 0
    · refine ⟨a,fun hz => one_ne_zero (α := F) ?_,he,?_⟩
      · exact ha.symm.trans (congrFun hz i)
      simpa only [base] using hb 0 (card_pos.mpr ⟨i,hh⟩)
    apply ih (S.erase i) (erase_ssubset hh) (fun j => D (a j))
    · exact fun h₀ => he fun j => congrFun h₀ j
    · intro j hj
      refine mem_erase.mpr ⟨fun h₀ => ?_,hs j (fun h₀ => ?_)⟩
      · subst j; simp [ha] at hj
      simp [a,h₀] at hj
    intro k hk
    rw [card_erase_of_mem hh] at hk
    have hd := congrArg D (hb k (by omega))
    simp only [map_sum,Derivation.leibniz,smul_eq_mul,map_zero,sum_add_distrib] at hd
    have ht := hb (k+1) (by omega)
    simp only [step] at ht
    rwa [show (∑ j, a j * D (jet D k (f j))) = 0 by simpa only [mul_comm] using ht,
      add_zero] at hd

theorem dependent {f : Fin n → F} (h : wronskian D f = 0) :
    ∃ a : Fin n → F, a ≠ 0 ∧ (∀ j, D (a j) = 0) ∧ ∑ j, f j * a j = 0 := by
  obtain ⟨c,hc,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (show (matrix D f).det = 0 from h)
  refine shrink D f univ c hc (fun _ _ => mem_univ _) ?_
  intro k hk
  rw [card_univ,Fintype.card_fin] at hk
  exact congrFun he ⟨k,hk⟩

end BeyondBox.Jet
