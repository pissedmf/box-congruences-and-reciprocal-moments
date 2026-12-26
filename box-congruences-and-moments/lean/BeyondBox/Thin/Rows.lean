module

public import BeyondBox.Thin.Groups

/-!
# Uniform row estimate for every subset and every allowed thinning factor
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

open Tail (Valid total error assign)

theorem control (m : Mertens) (a : Tail.Mean) (hc : 1 ≤ C) (h : Loss δ ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r →
      ∀ H, 1 ≤ H → H ≤ width ε (time X) → Control C X (time X) H ε K r := by
  have hd := h.pos
  obtain ⟨K,hk,he⟩ := Tail.setup a hc (show 0 < δ/2 by positivity) (by linarith [h.small])
  obtain ⟨Z,hz⟩ := eventually_atTop.1 he
  refine ⟨_,nonnegative (δ:=δ) (zero_lt_one.trans_le hc) hk h.ep,?_⟩
  filter_upwards [shifts h,eventually_ge_atTop Z] with X g hx
  intro r w H hl hu
  obtain ⟨b,rfl,hb⟩ := g H hl hu
  exact hb.estimate m (hz _ (hx.trans (le_mul_of_one_le_right hb.xp.le hb.low)) r (hb.window w))

def Rows (C X J H ε K : ℝ) (r : ℚ) : Prop :=
  ∀ {A B k c : ℝ} {n : ℕ} {S : Finset ℕ}, Box C X J ε k A B → 0 ≤ k → 0 < c → c ≤ C →
    (n:ℝ) ≤ B → (∀ i ∈ S, 0 < i ∧ (i:ℝ) ≤ A) → ∀ u : ℝ,
    ∑ i ∈ S, error r u (c/H/X) n i ≤
      8*exp k*S.card + K*J^2*(X/H)*exp (-ε*k)

theorem rows (m : Mertens) (a : Tail.Mean) (hc : 1 ≤ C) (h : Loss δ ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r →
      ∀ H, 1 ≤ H → H ≤ width ε (time X) → Rows C X (time X) H ε K r := by
  obtain ⟨K,hK,hh⟩ := control m a hc h
  have hp := zero_lt_one.trans_le hc
  have hd := h.ep
  have hu : 0 < 1-exp (-(16*ε/16)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  refine ⟨72*K*total (16*ε)^2,by unfold total; positivity,?_⟩
  filter_upwards [hh,eventually_ge_atTop C] with X hh hx'
  have hx := hp.trans_le hx'
  intro r hw H hH hH' A B k c n S h hk hc₀ hc₁ hn hs u
  have hv : 0 < H := zero_lt_one.trans_le hH
  have hc₂ : c/H ≤ X := (div_le_self hc₀.le hH).trans (hc₁.trans hx')
  let z := error r u (c/H/X) n
  let p (i) := z i ≤ 8*exp k
  rw [← sum_filter_add_sum_filter_not S p]
  apply add_le_add
  · have hh := sum_le_card_nsmul (S.filter p) z (8*exp k) fun _ hi => (mem_filter.mp hi).2
    rw [nsmul_eq_mul] at hh
    exact (hh.trans_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset p S)))
      (by positivity))
  have hg (i) (hi : i ∈ S.filter (fun i => ¬p i)) :
      ∃ b v f, Valid X (C/H) A B k r i (z i) b v f := by
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact assign (hs i hi).2 hn (hs i hi).1 hx (by positivity) (div_le_div_of_nonneg_right hc₁ hv.le) hc₂ hk (lt_of_not_ge he)
  exact (sum_groups (hh r hw H hH hH') h hv hx hk hd hK hg).trans_eq (by ring)


end Thin

end BeyondBox.Pairs
