module

public import BeyondBox.TwistLong.Minima
public import BeyondBox.TwistFrames.Main

/-!
# Ordinary roots in the extended one-point sieve
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistExtended

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open BeyondBox.TwistCensus.Branch BeyondBox.TwistEuler

variable {A B : ℤ} (hd : 4*A^3+27*B^2 ≠ 0)

abbrev Item := Entry (P (factorCount A B) (colors hd).bad) Root

def u (x : Item hd) : ℕ := m x.1 * x.2.1

def lam (x : Item hd) : ℝ := TwistLong.lam (u hd x) x.2.2

/-- Data for a finite family of ordinary projective roots. The last
condition excludes all branch lines from its minimizing vectors. -/
structure Regular (X : ℝ) (S : Finset (Item hd)) : Prop where
  root : ∀ x ∈ S, IsRoot A B (u hd x) x.2.2
  small : ∀ x ∈ S, (u hd x:ℝ) ≤ Real.sqrt X
  injective : Set.InjOn (fun x => (u hd x,x.2.1,x.2.2)) (S:Set (Item hd))
  nonzero : ∀ x ∈ S, ∀ v : Vec, v ≠ 0 → Span (u hd x) x.2.2 v →
    H v ≤ lam hd x → Q A B v ≠ 0

end BeyondBox.TwistExtended
