module

public import BeyondBox.LocalAssembly.Block

/-!
# Normalized record variation and an arithmetic coupling on a prescribed fine mesh
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh BeyondBox.MarkedComparison BeyondBox.MarkedThreshold Real

variable {ι : Type*} [Fintype ι] [Nonempty ι] {Q X k : ℕ} {I : ι → Segment}
  {M α : ι → ℝ} {D L η ρ δ : ℝ} {s : ℤ}

/-- The primary record is the actual ordered deletion kernel, completed by exact
    revelation on primary failure. The coupling bound is on the original tuples. -/
def Matched (z : Setup Q X I M α s D L ρ η) (k : ℕ) (δ : ℝ) : Prop :=
  let A := z.atlas k (z.mesh k (L^(-δ))) false
  let F := firstMiss Q I (layout X L ρ η α) (k+1)
  let B := primaryRate (k+1) α ρ η L
  let E := variationError (Fintype.card ι) s.natAbs B (allowance η L)
  0 < (∑ t : State Q I, μ s t) ∧
  0 < (∑ t : State Q I, ν s t) ∧
  |lawTV (fullRecord (kernel A) F) (μ s) (ν s) - B| ≤ E ∧
  ∃ P : State Q I → State Q I → ℝ, Couples (μ s) (ν s) P ∧
    ∑ x, ∑ y, (if stayed A (L^(-δ)) x y then 0 else P x y) ≤ B + E

namespace Block

variable {z : Setup Q X I M α s D L ρ η} (h : Block z k δ)
include h

theorem total :
    |(∑ t : State Q I, ν s t) - realVolume I * sigmaQ (Fintype.card ι) s.natAbs Q| ≤
      Q * realVolume I * allowance η L := by
  refine h.columns.total.trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) z.volume_pos.le) (rate_mem _ _ _ _ _).2)
    (allowance_mem z.one z.pos).1

theorem matched (hex : ∃ q ∈ Ico Q (2*Q), q.Coprime s.natAbs) : Matched z k δ := by
  have he := rpow_pos_of_pos z.positive (-δ)
  let C := z.mesh k (L^(-δ))
  let A := z.atlas k C false
  have hb := (rate_mem (k+1) α ρ η L).2
  have hd := h.budget C (z.mesh_valid k he h.small.mesh)
  obtain ⟨hp, hq, ht⟩ := hd.probability z.e.hs hex hb h.small.normalized h.total
  refine ⟨hp, hq, ht, ?_⟩
  have hm (x y : State Q I) (hc : A.matched x.val y.val) : stayed A (L^(-δ)) x y :=
    ⟨hc, A.same_coordinate hc (fun u hu => (z.fixed k C false u hu).symm),
      fun i => A.sign_retained hc (some i), fun i =>
        A.matched_ratio hc he.le (z.narrow k he.le) (some i) (positive_entry z.h.modulus y.prop _)⟩
  exact hd.coupled z.e.hs hex hb h.small.normalized h.total (stayed A (L^(-δ)))
    (fun x => hm x x (Or.inl rfl))
    fun x y _ hx hy => hm x y (A.match_success (z.faithful k C false) x.prop y.prop hx hy)

end Block

end BeyondBox.LocalAssembly
