module

public import BeyondBox.QuotientLift.Moves
public import Mathlib.Tactic.Linarith

/-!
# Local root tests from residue fields and odd contact
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open Polynomial

/-- The indicated automorphism carries roots of the quintic to roots. -/
def Stable (p : Qbar[X]) (s : ΓQ) : Prop := ∀ z, p.eval z = 0 → p.eval (s z) = 0

variable {p : Qbar[X]} {s : ΓQ}

lemma Stable.pow (h : Stable p s) (n : ℕ) : Stable p (s^n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ h ↦ h
  | succ n ih =>
    intro z hz
    rw [pow_succ',AlgEquiv.mul_apply]
    exact h _ (ih _ hz)

/-- A split test prime, with distinct reductions of the five geometric
roots. Only the values of reduction on the roots matter. -/
structure TestPrime (p : Qbar[X]) (s : ΓQ) where
  k : Type
  [field : Field k]
  prime : ℕ
  pr : Nat.Prime prime
  [char : CharP k prime]
  red : Qbar → k
  inj : ∀ x y, p.eval x = 0 → p.eval y = 0 → red x = red y → x = y
  frob : ∀ x, p.eval x = 0 → red (s x) = red x ^ prime

namespace TestPrime

attribute [local instance] field

variable (M : TestPrime p s)

/-- All reduced roots are defined over the extension of the specified degree. -/
def split (n : ℕ) : Prop := ∀ x, p.eval x = 0 → M.red x ^ (M.prime ^ n) = M.red x

lemma iterate (h : Stable p s) (x : Qbar) (hx : p.eval x = 0) (n : ℕ) :
    M.red ((s ^ n) x) = M.red x ^ (M.prime ^ n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,pow_one,AlgEquiv.one_apply]
  | succ n ih =>
    rw [pow_succ' s,AlgEquiv.mul_apply,M.frob _ (h.pow n _ hx),ih,pow_succ M.prime,pow_mul]

lemma split_iff (h : Stable p s) (n : ℕ) : M.split n ↔ ¬ Moves p (s ^ n) := by
  constructor
  · rintro hs ⟨x,hx,hne⟩
    exact hne (M.inj _ _ (h.pow n x hx) hx ((M.iterate h x hx n).trans (hs x hx)))
  · intro hn x hx
    rw [← M.iterate h x hx]
    apply congrArg M.red
    by_contra he
    exact hn ⟨x,hx,he⟩

lemma split_one (h : Stable p s) : M.split 1 ↔ ¬ Moves p s := by
  rw [M.split_iff h,pow_one]

end TestPrime

/-- Reduction at a good place, with the only inertia property needed
for a root-by-root calculation. -/
structure Reduction (p : Qbar[X]) (H : Subgroup ΓQ) where
  k : Type
  red : Qbar → k
  inertia : ∀ s ∈ H, ∀ z, p.eval z = 0 → red (s z) = red z

namespace Reduction

variable {H : Subgroup ΓQ} (M : Reduction p H)

def ordinary : Prop := ∀ x y, p.eval x = 0 → p.eval y = 0 → M.red x = M.red y → x = y

def paired : Prop := ∀ x y z, p.eval x = 0 → p.eval y = 0 → p.eval z = 0 →
  M.red y = M.red x → M.red z = M.red x → x = y ∨ x = z ∨ y = z

lemma ordinary_fixed (h : Stable p s) (hs : s ∈ H) (hm : M.ordinary) : ¬ Moves p s := by
  rintro ⟨x,hx,hn⟩
  exact hn (hm _ _ (h x hx) hx (M.inertia s hs x hx))

lemma paired_square (h : Stable p s) (hs : s ∈ H) (hm : M.paired) : ¬ Moves p (s^2) := by
  rintro ⟨x,hx,hn⟩
  rw [sq,AlgEquiv.mul_apply] at hn
  have h₁ := M.inertia s hs x hx
  have h₂ := M.inertia s hs _ (h x hx)
  rcases hm _ _ _ hx (h x hx) (h _ (h _ hx)) h₁ (h₂.trans h₁) with e|e|e
  · exact hn ((congrArg s e.symm).trans e.symm)
  · exact hn e.symm
  · have he := s.injective e
    exact hn (e.symm.trans he.symm)

end Reduction

/-- An odd contact with a pair of roots at half-integral distance
cannot split over an unramified extension. -/
structure OddContact (p : Qbar[X]) (H : Subgroup ΓQ) where
  val : Qbar → ℚ
  integral : ∀ z : Qbar, z ≠ 0 → (∀ s ∈ H, s z = z) → ∃ n : ℤ, val z = n
  pair : ∃ x y, p.eval x = 0 ∧ p.eval y = 0 ∧ x ≠ y ∧ val (x-y) = 1/2

theorem OddContact.moved {H : Subgroup ΓQ} (M : OddContact p H) : ∃ s ∈ H, Moves p s := by
  by_contra! hh
  obtain ⟨x,y,hx,hy,hne,hν⟩ := M.pair
  have h (s : ΓQ) (hs : s ∈ H) (z : Qbar) (hz : p.eval z = 0) : s z = z := by
    by_contra hn
    exact hh s hs ⟨z,hz,hn⟩
  obtain ⟨n,hn⟩ := M.integral (x-y) (sub_ne_zero.mpr hne) (fun s hs ↦ by
    rw [map_sub,h s hs x hx,h s hs y hy])
  have he : (2:ℤ) * n = 1 := by exact_mod_cast (by linarith : (2:ℚ) * n = 1)
  omega
end BeyondBox.QuotientLift
