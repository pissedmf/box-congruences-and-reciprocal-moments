module

public import BeyondBox.Tail.Group

/-!
# A uniform discrepancy estimate on arbitrary subsets of the rows
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins

namespace Tail

variable {A B C D X δ t l q : ℝ} {s : Finset Point} {r : ℚ}

variable {E F k K u c : ℝ} {n i : ℕ} {S : Finset ℕ}

theorem sum_groups (m : Control C X δ K r) (h : Box C X k A B)
    (hc : 0 < C) (hx : 0 < X) (hk : 0 ≤ k) (hd : 0 < δ) (hK : 0 < K)
    {z : ℕ → ℝ} (hh : ∀ i ∈ S, ∃ p v f, Valid X C A B k r i (z i) p v f) :
    ∑ i ∈ S, z i ≤ 72*K*X * (exp (-(δ/16)*k) * total δ^2) := by
  let _ : Nonempty Point := ⟨⟨0,0,0⟩⟩
  choose! p v f hv using hh
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem p hi) z]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (series hd k (S.image p)) (by positivity))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro a _
  refine group (v:=v) (f:=f) m h hc hx hk ?_
  intro i hi
  obtain ⟨hi',heq⟩ := mem_filter.mp hi
  rw [← heq]
  exact hv i hi'

def Rows (C X δ K : ℝ) (r : ℚ) : Prop :=
  ∀ {A B k c : ℝ} {n : ℕ} {S : Finset ℕ}, Box C X k A B → 0 ≤ k → 0 < c → c ≤ C →
    (n:ℝ) ≤ B → (∀ i ∈ S, 0 < i ∧ (i:ℝ) ≤ A) → ∀ u : ℝ,
    ∑ i ∈ S, error r u (c/X) n i ≤ 8*exp k*S.card + K*X*exp (-(δ/16)*k)

theorem rows (m : Mertens) (a : Mean) (hc : 1 ≤ C) (hd : 0 < δ) (hl : δ ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → Rows C X δ K r := by
  obtain ⟨K,hK,hh⟩ := control m a hc hd hl
  have hp := zero_lt_one.trans_le hc
  have hu : 0 < 1-exp (-(δ/16)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  refine ⟨72*K*total δ^2,by unfold total; positivity,?_⟩
  filter_upwards [hh,eventually_ge_atTop C] with X hh hx'
  have hx := hp.trans_le hx'
  intro r hw A B k c n S h hk hc₀ hc₁ hn hs u
  let z := error r u (c/X) n
  let p (i) := z i ≤ 8*exp k
  rw [← sum_filter_add_sum_filter_not S p]
  apply add_le_add
  · have hh := sum_le_card_nsmul (S.filter p) z (8*exp k) fun _ hi => (mem_filter.mp hi).2
    rw [nsmul_eq_mul] at hh
    exact (hh.trans_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset p S)))
      (by positivity))
  have hg (i) (hi : i ∈ S.filter (fun i => ¬p i)) :
      ∃ b v f, Valid X C A B k r i (z i) b v f := by
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact assign (hs i hi).2 hn (hs i hi).1 hx hc₀ hc₁ (hc₁.trans hx') hk (lt_of_not_ge he)
  exact (sum_groups (hh r hw) h hp hx hk hd hK hg).trans_eq (by ring)

end Tail

end BeyondBox.Pairs
