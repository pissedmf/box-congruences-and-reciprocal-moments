module

public import BeyondBox.Curves.Conclusion
public import BeyondBox.Slicing.Planes
public import BeyondBox.Slicing.Expansion

/-!
# Scalar budgets for the plane-curve estimates

A bounded constant factor at the endpoint is absorbed by shortening
the comparison lengths. The alphabet itself is left intact.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Curves
open scoped Classical

namespace BeyondBox.Slicing

open scoped Pointwise

variable {p k m n r : ℕ} [Fact p.Prime] {S : Finset (ZMod p)} {B C H : ℝ}
  {E : Finset (Fin 2 → ZMod p)} {linear : Bool}

def sides (S : Finset (ZMod p)) (_ : Fin 2) := S

def window (d : ℕ) := BoxMoments.Grid.simplex (Fin 2) d

/-- Both calls are instances of the same sparse estimate, on a plane
and on its d-fold product with a linear observation. -/
structure Budget (p k d : ℕ) [Fact p.Prime] (S : Finset (ZMod p)) (B : ℝ) : Prop where
  single : Sparse.Comparison p (fun _ : Fin 2 => lifts S) (window d) k B
  copies : Sparse.Comparison p (copied d (sides S)) (Curves.copies (Fin d) (window d)) k (B^d)

theorem rescale (hs : S.Nonempty) (hh : 1 ≤ H)
    (ht : (S.card : ℝ)^(m+1) ≤ H * p) :
    ∃ l : ℝ, 1 ≤ l ∧ l ≤ S.card ∧ Path.Fits (window (m+1)) (fun _ => l) p ∧
      1 ≤ penalty (sides S) (fun _ => l) ∧ penalty (sides S) (fun _ => l) ≤ H^2 := by
  let N := (S.card : ℝ)
  let l := max 1 (N/H)
  have hn : 1 ≤ N := Nat.one_le_cast.mpr hs.card_pos
  have hu : l ≤ N := max_le hn (div_le_self (by positivity) hh)
  have hl : 1 ≤ l := le_max_left _ _
  have hp := zero_lt_one.trans_le hh
  refine ⟨l,hl,hu,BoxMoments.Grid.simplex_fits hl ?_,?_⟩
  · unfold l
    rcases le_total (N/H) 1 with h|h
    · rw [max_eq_left h,one_pow]
      exact (Sparse.prime_one p).le
    rw [max_eq_right h,div_pow]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact ht.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hh (by omega)) (by positivity))
  · have he : penalty (sides S) (fun _ => l) = (N/l)^2 := by
      simp [penalty,sides,N,div_pow]
    rw [he]
    have hl' := zero_lt_one.trans_le hl
    have h₁ : 1 ≤ N/l := (one_le_div hl').mpr hu
    have h₂ : N/l ≤ H := by
      rw [div_le_iff₀ hl',mul_comm]
      exact (div_le_iff₀ hp).mp (le_max_right _ _)
    exact ⟨one_le_pow₀ h₁,pow_le_pow_left₀ (zero_le_one.trans h₁) h₂ 2⟩

end BeyondBox.Slicing
