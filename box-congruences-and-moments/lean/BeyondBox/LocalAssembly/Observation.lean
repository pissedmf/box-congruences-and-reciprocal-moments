module

public import BeyondBox.LocalAssembly.Block
public import BeyondBox.LocalTitchmarsh.Asymptotic

/-!
# From simultaneous three-cell cuts to all the subbox suprema
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh BeyondBox.MarkedComparison BeyondBox.MarkedThreshold Real

variable {ι : Type*} [Fintype ι] [Nonempty ι] {Q X k : ℕ} {I : ι → Segment}
  {M α : ι → ℝ} {D L η ρ δ : ℝ} {s : ℤ}

abbrev alphabet {κ ι γ β τ : Type*} [Fintype κ] [Fintype ι]
    {S : Search κ} {Ω : Finset (κ → ℕ)} (_ : Atlas S Ω ι γ β τ) := β

namespace Setup

variable (z : Setup Q X I M α s D L ρ η) (k : ℕ)

/-- The three cells depend on the subbox, but the set of possible cell names
    is always the same. This gives a fixed alphabet for simultaneous tests. -/
def observation (b : Bool) (g : ℕ → Subboxes I) :
    State Q I → alphabet (z.atlas k (z.three k default) b) → ℝ :=
  kernel (z.atlas k (z.three k g) b)

end Setup

namespace Block

variable {z : Setup Q X I M α s D L ρ η} (h : Block z k δ)
include h

theorem observations (g : ℕ → Subboxes I) :
    Budget (Fintype.card ι) s.natAbs Q (realVolume I) (primaryRate (k+1) α ρ η L)
      (allowance η L) (μ s) (ν s)
      (firstMiss Q I (layout X L ρ η α) (k+1))
      (bothMiss Q I (layout X L ρ η α) (k+1))
      (z.observation k false g) (z.observation k true g) :=
  h.budget _ (z.three_valid k g h.small.cells)

theorem price : realVolume I * primaryRate (k+1) α ρ η L * allowance η L ≤
    realVolume I * primaryRate (k+1) α ρ η L :=
  mul_le_of_le_one_right (mul_nonneg z.volume_pos.le (rate_mem _ _ _ _ _).1)
    (h.observations default).small

theorem weighted (w : (Option ι → ℕ) → ℝ)
    (he : ∑ t : State Q I, |μ s t - w t.val| ≤ Q * realVolume I * primaryRate (k+1) α ρ η L) :
    countError Q I s w ≤ (15 + 4 * blockConstant (Fintype.card ι) s.natAbs) *
      (Q * realVolume I * primaryRate (k+1) α ρ η L) := by
  have ht := weighted_count (μ' := fun t : State Q I => w t.val) (m := fun t => t.val none)
    (box := fun (J : Subboxes I) t => inside J.val (sides t.val))
    (label := mark (primesThrough L ρ)) (T := fun q J => mainMass s q J.val)
    h.observations (z.decode k) (fun _ hq J => (h.columns.mass hq J).trans h.price) he
  refine le_trans (le_of_eq (sum_congr rfl fun q hq => ?_)) ht
  apply congrArg iSup
  funext J
  rw [sum_at_modulus (ambient_cover hq J)]
  rfl

theorem counts :
    countError Q I s (mangoldtValue s) ≤ (15 + 4 * blockConstant (Fintype.card ι) s.natAbs) *
      (Q * realVolume I * primaryRate (k+1) α ρ η L) ∧
    countError Q I s (orderedPrime s) ≤ (15 + 4 * blockConstant (Fintype.card ι) s.natAbs) *
      (Q * realVolume I * primaryRate (k+1) α ρ η L) := by
  refine ⟨h.weighted _ ?_, h.weighted _ h.powers⟩
  simp only [μ, sub_self, abs_zero, sum_const_zero]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) z.volume_pos.le) (rate_mem _ _ _ _ _).1

theorem joint :
    lawError Q I s (primesThrough L ρ) ≤ (14 + 4 * blockConstant (Fintype.card ι) s.natAbs) *
      (Q * realVolume I * primaryRate (k+1) α ρ η L) := by
  let U := primesThrough L ρ
  have ht := budget_law (m := fun t : State Q I => t.val none)
    (box := fun J : Subboxes I => fun t => inside J.val (sides t.val)) (label := mark U)
    (W := fun q J y => mainMass s q J.val * observed U s q y)
    h.observations (z.decode k) (fun _ hq J A => by
      refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_))
        ((h.columns.atoms hq J A).trans h.price)
      unfold mark
      refine congrArg (fun u : ℝ => |u - _|) (sum_congr rfl fun t _ => ?_)
      unfold U primesThrough SiftTuples.logPrimes
      split_ifs <;> rfl)
  refine le_trans (le_of_eq (sum_congr rfl fun q hq => ?_)) ht
  apply congrArg iSup
  funext J
  apply tsum_congr
  intro y
  unfold mark μ
  rw [atom_at_modulus (ambient_cover hq J)]
  rfl

end Block

end BeyondBox.LocalAssembly
