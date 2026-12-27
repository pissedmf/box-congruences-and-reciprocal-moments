module

public import BeyondBox.CurveValuation.Threshold
public import BeyondBox.FibreFamily.Orient

/-!
# A uniform low-coordinate bound on the special component
-/

@[expose] public section

noncomputable section

open Filter Finset BeyondBox.Size BeyondBox.FibreFamily BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.CurveValuation

open Geometric

variable {d N : ℕ} {γ : Fin 2 → ℝ} {ζ : ℝ}

namespace Site

variable (S : Site d γ)

def swap : Site d (γ ∘ flip) where
  K := S.K
  D := S.D
  A := S.A
  z := S.z
  gauss := S.gauss
  m := S.m
  b := S.b
  r := S.r
  scaling := S.scaling
  table := S.table.swap
  constant := S.table.over_swap S.constant
  prime := S.prime
  charField := S.charField
  isPrime := S.isPrime

theorem turn {M : ℕ} (h : S.Fits ζ M) : S.swap.Fits ζ M := by
  refine ⟨h.length,h.poles,h.large,h.frozen,?_⟩
  intro κ hpos hκ
  obtain ⟨⟨p,q⟩,hp,he⟩ := h.tested (κ ∘ flip) (by simpa [add_comm] using hpos)
    (fun j => hκ (flip j))
  obtain ⟨hp,hq⟩ := mem_product.mp hp
  rw [show (κ ∘ flip) ∘ flip = κ from funext fun i => by simp] at hq
  refine ⟨(q,p),mem_product.mpr ⟨hq,hp⟩,(S.table.passes_swap _).mpr ?_⟩
  have hm (a b : FibreFamily.Test) : (a*b).turned = a.turned*b.turned := map_mul _ _ _
  change S.table.passes (witness q * (witness p).turned).turned
  rw [hm,FibreFamily.Test.twice,mul_comm]
  exact he

end Site

/-- The same integer can be used for the four cutoffs in the local
assertion. Here projection dimension means the transcendence rank of
the low-coordinate residues at the specified generic point. Each chosen
test is one product that also works in the opposite coordinate order. -/
theorem local_bound (hr : ResultantInput) (hd : 0 < d) (hζ : 0 < ζ)
    (hγ : γ 0+γ 1 < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ S : Site d γ, S.Fits ζ M →
      ∀ T : Special S.table.contact, (S.table.contact.projected T.k:ℝ) ≤ δ*S.m := by
  obtain ⟨N,hN⟩ := exists_nat_gt (8 / δ)
  have hn : 0 < N := Nat.cast_pos.mp ((by positivity : (0:ℝ) < 8 / δ).trans hN)
  have hN' : 8 ≤ δ*N := by rw [mul_comm]; exact ((div_lt_iff₀ hδ).mp hN).le
  have hg : (γ ∘ flip) 0 + (γ ∘ flip) 1 < 1 := by
    simpa [add_comm] using hγ
  obtain ⟨M,hM⟩ := thresholds hr hd hn hζ hγ
  obtain ⟨L,hL⟩ := thresholds hr hd hn hζ hg
  refine ⟨max M L,fun S hs T => ?_⟩
  by_contra! h
  rcases S.table.orientation T hN' h with h₀|h₁
  · exact hM S (hs.weaken (le_max_left _ _)) h₀
  exact hL S.swap ((S.turn hs).weaken (le_max_right _ _)) h₁

end BeyondBox.CurveValuation
