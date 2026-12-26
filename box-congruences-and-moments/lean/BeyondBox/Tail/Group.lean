module

public import BeyondBox.Tail.Geometric

/-!
# Counting rows in a group by triples and admissible factors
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

structure Box (C X k A B : ℝ) : Prop where
  left : 0 ≤ A
  right : 0 ≤ B
  area : A*B ≤ C^2*X^2
  size : A+B ≤ 2*C*X*exp (2*k)

variable {p : ℕ × ℕ}

theorem Box.adjust (h : Box C X k A B) (hc : 0 < C) (hx : 0 < X)
    (hk : 0 ≤ k) (p : ℕ × ℕ) :
    1 ≤ first k p * second p ∧
    (A/second p)*(B/first k p) ≤ top C X (first k p*second p) ∧
    A/second p + B/first k p ≤ 2*C*X*(first k p*second p)^2 := by
  have hi : 1 ≤ second p := one_le_exp (Nat.cast_nonneg _)
  have hj : 1 ≤ first k p := one_le_exp (by positivity)
  have hu : exp (2*k) ≤ (first k p*second p)^2 := by
    rw [first,second,← exp_add,← exp_natCast_mul,Nat.cast_ofNat,exp_le_exp]
    linarith [Nat.cast_nonneg (α:=ℝ) p.1,Nat.cast_nonneg (α:=ℝ) p.2]
  refine ⟨one_le_mul_of_one_le_of_one_le hj hi,?_,?_⟩
  · rw [div_mul_div_comm,mul_comm (second p),top]
    exact div_le_div_of_nonneg_right h.area (by unfold first second; positivity)
  exact (add_le_add (div_le_self h.left hi) (div_le_self h.right hj)).trans
    (h.size.trans (mul_le_mul_of_nonneg_left hu (by positivity)))

theorem cardinal {v : ℕ → Point} {f : ℕ → ℕ} (p : ℕ × ℕ)
    (hf : ∀ i ∈ S, 0 < f i) (hu : ∀ i ∈ S, (f i:ℝ) ≤ 3*second p)
    (he : ∀ i ∈ S, (v i).x*f i = i) :
    (S.card:ℝ) ≤ (S.image v).card * (3*second p) := by
  have hh : S.card ≤ ((S.image v) ×ˢ segmentN ⌊3*second p⌋₊).card := by
    apply card_le_card_of_injOn (fun i => (v i,f i))
    · intro i hi
      exact mem_product.mpr ⟨mem_image_of_mem _ hi,mem_Icc.mpr ⟨hf i hi,Nat.le_floor (hu i hi)⟩⟩
    intro i hi j hj hij
    exact (he i hi).symm.trans ((congrArg (fun q : Point × ℕ => q.1.x*q.2) hij).trans (he j hj))
  rw [card_product,segment_card] at hh
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (by unfold second; positivity)) (Nat.cast_nonneg _)

theorem group (m : Control C X δ K r) (h : Box C X k A B)
    (hc : 0 < C) (hx : 0 < X) (hk : 0 ≤ k)
    {z : ℕ → ℝ} {v : ℕ → Point} {f : ℕ → ℕ}
    (hh : ∀ i ∈ S, Valid X C A B k r i (z i) p (v i) (f i)) :
    ∑ i ∈ S, z i ≤ 72*K*X*decay δ k p := by
  have hm := cardinal (v:=v) (f:=f) p (fun i hi => (hh i hi).2.2.1)
    (fun i hi => (hh i hi).2.1) (fun i hi => (hh i hi).2.2.2.1)
  obtain ⟨hd,ha,hb⟩ := h.adjust hc hx hk p
  have hs := m (s:=S.image v) hd ha hb (by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact (hh i hi).2.2.2.2)
  have he := sum_le_card_nsmul S z (24*first k p) (fun i hi => (hh i hi).1)
  rw [nsmul_eq_mul] at he
  refine (he.trans (mul_le_mul_of_nonneg_right hm (by unfold first; positivity))).trans ?_
  unfold decay
  linarith only [hs]

end Tail

end BeyondBox.Pairs
