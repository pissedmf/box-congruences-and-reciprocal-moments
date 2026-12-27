module

public import BeyondBox.TupleBudgets.Geometry
public import BeyondBox.TupleBudgets.Cost

/-!
# Double failure from raw search geometry and the Mertens product
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TupleBudgets

open BeyondBox.SiftTuples Real Filter

open BeyondBox.LocalTitchmarsh

/-- k labelled coordinates and the modulus. The selected index l can be
any of them. The estimate is uniform over all choices of the domain and over
subsets of tuples failing both searches. -/
theorem double_eventually (ι : Type*) [Fintype ι] (P : ProductInput)
    {s : ℤ} (hs : s ≠ 0) {K : ℕ} (hk : 0 < K)
    {A η : ℝ} (hA : 0 < A) (hη : 0 < η) (hη' : η ≤ 1/2) :
    ∀ᶠ L : ℝ in atTop, ∀ {X : ℕ} {Ω : Finset (Option ι → ℕ)}, Support Ω s X L →
      ∀ (D : Box ι) (l : Option ι) (F : Finset Ω), Geometry D L A η X → Witness D L η →
      (∀ x ∈ F, D.large.failsAll K (distinguished l x)) →
      (∀ x ∈ F, ∀ i, (D.rest i).failsAll K (remaining l x i)) →
      (∑ x ∈ F, (mangoldtValue s x.val + model (tupleProduct x) s)) ≤
        exp (3*L/4) + D.size * D.shareFor K (Sum.inl : Fin 4 → Lists) * L^(-(η/2)) := by
  filter_upwards [scale_eventually P hA hη hη', cut_eventually P s, power_budget ι,
    reserve_share ι hk hη (by linarith), price_eventually ι P s K hη] with L g c p r t
  intro X Ω h D l F geo w hl ho
  have hU : 0 ≤ 2*L := by linarith [g.large]
  have hW : 0 ≤ modelMajorant P L :=
    mul_nonneg (div_nonneg (by norm_num) P.positive.le) (zero_le_one.trans g.logLarge)
  have hpr := pattern_saving D K (cut L) hU hW g.positive (geo.largest.accurate g K)
    (fun i => (geo.others i).accurate g K) (r D w) (t D geo.largest.extra)
  refine le_trans ?_ (add_le_add le_rfl hpr)
  refine exceptional_tuples F (D.search K) D.component (remaining l) (distinguished l)
    (fun y => ∏ i, y i) s (split_injective l) (fun x hx => D.coverage (hl x hx) (ho x hx))
    (Cut.cut_pos L) (Cut.depth_le L) ?_ ?_ (fun x => mangoldtValue s x.val)
    (fun x => model (tupleProduct x) s) hU hW ?_ ?_ ?_
  · intro t _ y hy
    obtain ⟨hy₀,hy₁⟩ := geo.products y
      (fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hy i)).1)
    exact ⟨Nat.mul_pos hy₀ (Int.natAbs_pos.mpr hs),
      (Nat.mul_le_mul_right _ hy₁).trans_lt (c.product_below h.pos h.upper hs)⟩
  · intro t _ x _ p hp
    rw [shifted_eq]
    exact c.extra h x (geo.largest.extra ▸ (show p ∈ D.large.extra from hp))
  · intro x _ hx
    rw [shifted_eq] at hx
    exact h.prime x hx
  · intro x _
    have hm := mem_Ioc.mp (h.base x.val x.prop)
    rw [Fintype.prod_option] at hm
    exact c.model_le h.pos h.upper hs hm.1 hm.2
  · simpa only [shifted_eq] using higher_charge h (p h) F

end BeyondBox.TupleBudgets
