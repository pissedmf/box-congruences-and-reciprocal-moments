module

public import BeyondBox.Thin.Bound

/-!
# Recombining the discrepancies for long and short rectangles
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Arc Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

open Tail (Valid first second cardinal decay total assign error)

variable {c u : ℝ} {S : Finset ℕ}

structure Box (C X J ε k A B : ℝ) : Prop where
  left : 0 ≤ A
  right : 0 ≤ B
  area : A*B ≤ C^2*X^2
  size : (1+2*ε)*J ≤ k ∨ A+B ≤ 2*C*X*exp J

variable {p : ℕ × ℕ}

theorem Box.adjust (h : Box C X J ε k A B) (hk : 0 ≤ k) (p : ℕ × ℕ) :
    1 ≤ first k p * second p ∧
    (A/second p)*(B/first k p) ≤ top C X (first k p*second p) ∧
    ((1+2*ε)*J ≤ log (first k p*second p) ∨ A/second p + B/first k p ≤ 2*C*X*exp J) := by
  have hi : 1 ≤ second p := one_le_exp (Nat.cast_nonneg _)
  have hj : 1 ≤ first k p := one_le_exp (by positivity)
  refine ⟨one_le_mul_of_one_le_of_one_le hj hi,?_,?_⟩
  · rw [div_mul_div_comm,mul_comm (second p),top]
    exact div_le_div_of_nonneg_right h.area (by unfold first second; positivity)
  rcases h.size with hh|hh
  · left
    rw [first,second,← exp_add,log_exp]
    linarith [Nat.cast_nonneg (α:=ℝ) p.1,Nat.cast_nonneg (α:=ℝ) p.2]
  exact Or.inr ((add_le_add (div_le_self h.left hi) (div_le_self h.right hj)).trans hh)

theorem group (m : Control C X J H ε K r) (h : Box C X J ε k A B)
    (hk : 0 ≤ k)
    {z : ℕ → ℝ} {v : ℕ → Point} {f : ℕ → ℕ}
    (hh : ∀ i ∈ S, Valid X (C/H) A B k r i (z i) p (v i) (f i)) :
    ∑ i ∈ S, z i ≤ 72*K*J^2*(X/H)*decay (16*ε) k p := by
  have hm := cardinal (v:=v) (f:=f) p (fun i hi => (hh i hi).2.2.1)
    (fun i hi => (hh i hi).2.1) (fun i hi => (hh i hi).2.2.2.1)
  obtain ⟨hd,ha,hb⟩ := h.adjust hk p
  have hs := m (s:=S.image v) hd ha hb (by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact (hh i hi).2.2.2.2)
  have he := sum_le_card_nsmul S z (24*first k p) (fun i hi => (hh i hi).1)
  rw [nsmul_eq_mul] at he
  refine (he.trans (mul_le_mul_of_nonneg_right hm (by unfold first; positivity))).trans ?_
  rw [decay,show 16*ε/16 = ε by ring]
  linarith only [hs]

theorem sum_groups (m : Control C X J H ε K r) (h : Box C X J ε k A B)
    (hH : 0 < H) (hx : 0 < X) (hk : 0 ≤ k) (hd : 0 < ε) (hK : 0 < K)
    {z : ℕ → ℝ} (hh : ∀ i ∈ S, ∃ p v f, Valid X (C/H) A B k r i (z i) p v f) :
    ∑ i ∈ S, z i ≤ 72*K*J^2*(X/H) * (exp (-ε*k) * total (16*ε)^2) := by
  let _ : Nonempty Point := ⟨⟨0,0,0⟩⟩
  choose! p v f hv using hh
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem p hi) z]
  have ht := Tail.series (show 0 < 16*ε by positivity) k (S.image p)
  rw [show 16*ε/16 = ε by ring] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro a _
  refine group (v:=v) (f:=f) m h hk ?_
  intro i hi
  obtain ⟨hi',heq⟩ := mem_filter.mp hi
  rw [← heq]
  exact hv i hi'


end Thin

end BeyondBox.Pairs
