module

public import BeyondBox.MarkedComparison.Literature

/-!
# Comparison for arbitrary adaptive cuts in one Cartesian product
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Real

namespace Layout

variable {κ ι γ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ] [Fintype ι]
    {D : Layout κ} {J : Option κ → Finset ℕ} {s : ℤ} {X K w : ℕ}
    {G : Location D X K w} {V : Ambient J s X} {P F Z R : ℝ}

omit [DecidableEq κ] in
theorem tag_limit (D : Layout κ) (K : ℕ) (L : Finset ℕ) :
    ((D.search K).subsearch L).card ≤ 8 * Fintype.card κ * D.cap ^ K := by
  have h : ((D.search K).subsearch L).card ≤ (D.search K).tags.card := by
    refine (card_le_card (filter_subset _ _)).trans_eq ?_
    rw [card_univ,Fintype.card_coe]
  exact h.trans (D.count_tags K)

/-- Common size conditions. Z is a majorant for the number of tags and all
logarithmic losses, while R is the final saving. -/
structure Sizes (D : Layout κ) (s : ℤ) (X K w : ℕ) (P Z R : ℝ) : Prop where
  hw : 1 < w
  hwX : w ≤ X
  hs : 0 < s.natAbs
  hsw : s.natAbs ≤ w
  hP : 2 ≤ P
  hp : P^2 ≤ w
  hlog : (1 + log X)^((Fintype.card (Option κ) + 1)^2) ≤ Z
  hamp : log ((X + s.natAbs : ℕ):ℝ) + 8 * (1 + 4 * log w) ≤ Z
  hδ : displacement w (X*s.natAbs) ≤ 1/P
  hT : ((8 * Fintype.card κ * D.cap ^ K : ℕ) : ℝ) ≤ Z
  hR : 0 < R
  hPR : Z^6 * R ≤ P

variable (hk : Fintype.card (Option ι) = K)
    (I : ∀ u : ↥(D.search K).tags, Partition.Intervals J ((D.search K).coord u.val.1) γ)

/-- Faithful encoding of any collection of primary and reserve lists. -/
def records (V : Ambient J s X) (L : Finset ℕ) :=
  (D.search K).canonical L hk (fun u =>
    Partition.fromBox ((D.search K).labelsOf u hk) V.positive (I u))

/-- Primary and reserve comparison, with one shared set of parameters.
The cell choices may depend on the whole residual tuple, including q. -/
theorem labelled_comparison (H : Literature ι G V P) (hH : H.Precision F Z)
    (h : Sizes D s X K w P Z R) (hF : 0 ≤ F)
    (hC : ∀ u, ∀ y, (((I u).cells y).card:ℝ) ≤ F)
    (hI : ∀ u, ∀ y, ∀ c ∈ (I u).cells y, (I u).upper y c ≤ V.ceiling ((D.search K).coord u.val.1))
    (L : Finset ℕ) :
    ∑ b, |∑ x : ↥(Fintype.piFinset J),
      (mangoldt s (∏ i, x.val i) - integerWeight s (∏ i, x.val i)) *
        (records hk I V L).K x.val b| ≤ 15 * X / R := by
  let A := fun u => (D.search K).labelsOf u hk
  have hT := (Nat.cast_le.mpr (D.tag_limit K L) : (((D.search K).subsearch L).card:ℝ) ≤
    ((8 * Fintype.card κ * D.cap ^ K : ℕ):ℝ)).trans h.hT
  exact marked_from_external (records hk I V L) V.product_bound h.hw h.hwX h.hs h.hsw
    h.hP h.hp h.hlog h.hamp h.hδ
    (fun u => G.geometry V (A u) (I u) (hI u) hk hF (hC u))
    (fun u => H.external (A u) (I u) (hI u) hk hF (hC u))
    hT (fun u _ => H.precision (A u) (I u) (hI u) hk hF (hC u) hH) h.hR h.hPR

theorem records_primary (V : Ambient J s X) (x : Option κ → ℕ) :
    ∑ b, (records hk I V (Slot.block κ false)).K x b =
      if (D.search K).failed (Slot.block κ false) x then 0 else 1 :=
  Search.primary_row hk _ Slot.all_eq Slot.block_lt x

theorem records_reserve (V : Ambient J s X) (x : Option κ → ℕ) :
    ∑ b, (records hk I V (Slot.block κ true)).K x b =
      if (D.search K).failed (Slot.block κ false) x ∧
          ¬ (D.search K).failed (D.search K).lists x then 1 else 0 :=
  Search.reserve_row hk _ Slot.all_eq Slot.block_lt x

end Layout

end BeyondBox.MarkedComparison
