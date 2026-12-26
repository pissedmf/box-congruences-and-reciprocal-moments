module

public import BeyondBox.Generic.Projection

/-!
# A uniform hypersurface for critical values of bounded path systems
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Generic

variable {ι σ η : Type*} [Fintype ι] [Fintype σ] [Fintype η]

universe v

/-- The characteristic and degree thresholds work for all systems
of the specified complexity, and all path degrees up to k. -/
theorem uniform (d : σ → ℕ) (π : η → ι) (k : ℕ) :
    ∃ b : ℕ, ∀ (L : Type v) [Field L], (∀ m : ℕ, 0 < m → m ≤ b → (m : L) ≠ 0) →
      ∀ P : σ → MvPolynomial ι L, (∀ s, (P s).totalDegree ≤ d s) →
      ∃ H : MvPolynomial η L, H ≠ 0 ∧ H.totalDegree ≤ b ∧
        ∀ a ≤ k, ∀ u ∈ Critical P π a, MvPolynomial.eval u H = 0 := by
  have step (a : ℕ) : ∃ b : ℕ, ∀ (L : Type v) [Field L],
      (∀ m : ℕ, 0 < m → m ≤ b → (m : L) ≠ 0) →
      ∀ P : σ → MvPolynomial ι L, (∀ s, (P s).totalDegree ≤ d s) →
      ∃ H : MvPolynomial η L, H ≠ 0 ∧ H.totalDegree ≤ b ∧
        ∀ u ∈ Critical P π a, MvPolynomial.eval u H = 0 := by
    by_contra! he
    choose F f hF P hd hp using he
    let : ∀ n, Field (F n) := f
    exact critical_not_dense (F := F) hF P d hd π a hp
  induction k with
  | zero =>
    obtain ⟨b,h⟩ := step 0
    refine ⟨b,fun L _ hL P hd => ?_⟩
    obtain ⟨H,hH,hd',ht⟩ := h L hL P hd
    exact ⟨H,hH,hd',fun a ha => Nat.eq_zero_of_le_zero ha ▸ ht⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := step (k+1)
    refine ⟨b+c,fun L _ hL P hd => ?_⟩
    obtain ⟨H,hH,dH,tH⟩ := hb L (fun m hm hl => hL m hm (by omega)) P hd
    obtain ⟨G,hG,dG,tG⟩ := hc L (fun m hm hl => hL m hm (by omega)) P hd
    refine ⟨H*G,mul_ne_zero hH hG,(MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add dH dG),fun a ha u hu => ?_⟩
    rw [map_mul]
    rcases ha.eq_or_lt with rfl|h
    · rw [tG _ hu,mul_zero]
    rw [tH a (by omega) _ hu,zero_mul]

end BeyondBox.Generic
