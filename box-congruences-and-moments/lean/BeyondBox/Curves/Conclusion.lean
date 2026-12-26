module

public import BeyondBox.Curves.Estimate

/-!
# The scalar curve bound, including the exceptional points

All constants are visible. The sparse comparison is applied on the
actual lifted product set. The singular allowance can also be used for
any bounded number of points where the normalization chart is missing.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.Curves

open scoped Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ : Finset (ι → ℕ)}
  {p k n : ℕ} [Fact p.Prime] {F : Equations ι p} {S : ι → Finset (ZMod p)}
  {C A ε : ℝ}

def copied (n : ℕ) (S : ι → Finset (ZMod p)) (j : Fin n × ι) := lifts (S j.2)

theorem volume (n : ℕ) (S : ι → Finset (ZMod p)) :
    (box (copied n S)).card = (box S).card ^ n := by
  rw [card_box,card_box,Fintype.prod_prod_type]
  simp [copied]

theorem loss (hA : 1 ≤ A) (he : 0 ≤ ε) (hs : ∀ j, (S j).Nonempty)
    (hc : Sparse.Comparison p (copied (n+1) S) (copies (Fin (n+1)) Λ) k
      (A * ((box (copied (n+1) S)).card : ℝ)^ε)) :
    1 ≤ A * ((box S).card : ℝ)^ε ∧
    Sparse.Comparison p (copied (n+1) S) (copies (Fin (n+1)) Λ) k
      ((A * ((box S).card : ℝ)^ε)^(n+1)) := by
  have hM : 1 ≤ ((box S).card : ℝ) := by
    rw [card_box,Nat.cast_prod]
    exact one_le_prod₀ fun i _ => Nat.one_le_cast.mpr (hs i).card_pos
  refine ⟨one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hM he),?_⟩
  intro θ ht G E hE hg
  have h := hc θ ht G E hE hg
  rw [volume,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    mul_comm (↑(n+1) : ℝ) ε, Real.rpow_mul_natCast (Nat.cast_nonneg _)] at h
  rw [mul_pow]
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_self_pow₀ hA (Nat.succ_ne_zero _)) (by positivity)) ?_)
  exact prod_nonneg fun _ _ => phi_nonneg _ _ _

theorem curve (hA : 1 ≤ A) (he : 0 ≤ ε)
    (hw : Path.Window Λ) (hf : ∀ Q ∈ F, BoxMoments.Grid.Supported Λ Q)
    (hs : ∀ i, (S i).Nonempty) (hl : Path.Fits Λ (lengths S) p)
    (hc : Sparse.Comparison p (copied (n+1) S) (copies (Fin (n+1)) Λ) k
      (A * ((box (copied (n+1) S)).card : ℝ)^ε))
    (E X : Finset (ι → ZMod p)) (hx : X ⊆ box S) {r : ℕ} (hr : (E \ X).card ≤ r)
    (u : X → Closure p) (P : ι → Poly p)
    (h : Parametrized F k Subtype.val u P)
    {i : ι} (hi : (P i).natDegree = n+1) (hC : 0 ≤ C)
    (hd : ((S i + S i).card : ℝ) ≤ C * (S i).card) :
    (E.card : ℝ) ≤ cost n k (Fintype.card ι) C * (A * ((box S).card : ℝ)^ε) *
      root (n+1) (S i).card + r := by
  obtain ⟨hb,hc'⟩ := loss hA he hs hc
  have hm := points h Subtype.val_injective (fun x => hx x.property)
    hw hf hs hl hc' hi hb hC hd
  rw [Fintype.card_coe] at hm
  have hh : E.card ≤ X.card + r :=
    (card_le_card (show E ⊆ X ∪ (E \ X) from fun x he => by
      by_cases hx : x ∈ X
      · exact mem_union_left _ hx
      exact mem_union_right _ (mem_sdiff.mpr ⟨he,hx⟩))).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left hr _))
  exact (Nat.cast_le.mpr hh).trans (by rw [Nat.cast_add]; exact add_le_add_left hm _)

end BeyondBox.Curves
