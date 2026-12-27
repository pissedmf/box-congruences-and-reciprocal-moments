module

public import BeyondBox.TwistFrames.Constrained

/-!
# Linear factors and colors of good prime roots
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

variable {n : ℕ}

structure Colors (A B : ℤ) (J : Finset (Fin (n+1))) where
  bad : Finset ℕ
  good : ∀ p : ℕ, p.Prime → p ∉ bad → ¬ (p:ℤ) ∣ 4*A^3+27*B^2
  color : ℕ → Root → Fin (n+1)
  linear : ∀ i ∈ J, ∃ a b : ℤ, ∀ v : Vec, VPrim v → 0 < Q A B v →
    a*v.1+b*v.2 ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∉ bad → ∀ h : ℕ, 0 < h → ∀ r,
      IsRoot A B (p^h) r → color p (down p r) = i → Span (p^h) r v →
        (p:ℤ)^(2*h) ∣ a*v.1+b*v.2

variable {A B : ℤ} {J : Finset (Fin (n+1))}

def Colors.r (D : Colors A B J) (p : ℕ) (i : Fin (n+1)) : ℕ :=
  ((rootSet A B p).filter fun x => D.color p x = i).card

def R (A B : ℤ) (p h : ℕ) := (rootSet A B (p^h)).card

theorem Colors.total (D : Colors A B J) (p : ℕ) :
    ∑ i, D.r p i = (rootSet A B p).card := by
  symm
  exact card_eq_sum_card_fiberwise (fun v _ => mem_univ (D.color p v))

end BeyondBox.TwistFrames
