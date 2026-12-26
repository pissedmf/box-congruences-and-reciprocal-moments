module

public import BeyondBox.Limit.Residue

/-!
# The restricted divisor sum and its exact pair interpretation
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins BeyondBox.Pairs.Dilation
open scoped Topology

namespace Limit

variable {α u l A B C X δ t c ε η : ℝ} {r : ℚ} {P Q : ℕ → Prop} {w i j : ℕ}

variable {R : ℝ → ℝ → Prop}

variable {a b x y : ℝ} {f g : ℝ → ℝ → ℝ}

variable {s z d e : ℝ} {n : ℕ}

variable {p q m : ℕ}

namespace Restricted

variable {k z : ℤ}

def domain (X A : ℝ) := segmentN ⌊A*X⌋₊ ×ˢ segmentN ⌊X⌋₊

def tau (X A : ℝ) (w : ℕ) :=
  ((domain X A).filter fun v => v.1*v.2 = w).card

def block (r : ℚ) (s X A : ℝ) : ℝ :=
  ∑ k ∈ residues r s X, ∑ w ∈ segmentN ⌊A*X^2⌋₊,
    if congruent r w k then (tau X A w:ℝ) else 0

theorem product_domain (hx : 0 < X) (ha : 0 < A) :
    ∀ v ∈ domain X A, v.1*v.2 ∈ segmentN ⌊A*X^2⌋₊ := by
  rintro ⟨i,j⟩ hv
  obtain ⟨hi,hj⟩ := mem_product.mp hv
  obtain ⟨hi,h₁⟩ := mem_Icc.mp hi
  obtain ⟨hj,h₂⟩ := mem_Icc.mp hj
  refine mem_Icc.mpr ⟨Nat.mul_pos hi hj,?_⟩
  exact product_cut (show (A*X)*X ≤ A*X^2 by exact le_of_eq (by ring))
    ((Nat.le_floor_iff (by positivity)).mp h₁) ((Nat.le_floor_iff hx.le).mp h₂)

theorem one_residue (r : ℚ) (k : ℤ) (hx : 0 < X) (ha : 0 < A) :
    (∑ w ∈ segmentN ⌊A*X^2⌋₊, if congruent r w k then (tau X A w:ℝ) else 0) =
    ∑ v ∈ domain X A, if congruent r (v.1*v.2) k then (1:ℝ) else 0 := by
  rw [← sum_fiberwise_of_maps_to (product_domain hx ha)]
  apply sum_congr rfl
  intro w _
  have he : ∀ v ∈ (domain X A).filter (fun v => v.1*v.2=w),
      (if congruent r (v.1*v.2) k then (1:ℝ) else 0) =
        if congruent r w k then 1 else 0 :=
    fun _ hv => by rw [(mem_filter.mp hv).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,tau]
  split <;> simp

theorem once (r : ℚ) (w : ℕ) (hx : 0 < X) (hs : 2*s < X) :
    ∑ k ∈ residues r s X, (if congruent r w k then (1:ℝ) else 0) =
      if closed r (-(s/X)) (2*s/X) w then 1 else 0 := by
  split
  · rename_i hv
    obtain ⟨k,hk,hc⟩ := correspondence.mp hv
    rw [sum_eq_single_of_mem k hk,ite_eq_left hc]
    intro z hz hn
    exact ite_eq_right fun h => hn (unique hx hs hz hk h hc)
  rename_i hv
  exact sum_eq_zero fun k hk => ite_eq_right fun he => hv (correspondence.mpr ⟨k,hk,he⟩)

theorem identity (r : ℚ) (hx : 0 < X) (ha : 0 < A) (hs : 2*s < X) :
    block r s X A = (rect (closed r (-(s/X)) (2*s/X)) X A 1).card := by
  unfold block
  simp_rw [one_residue r _ hx ha]
  rw [sum_comm,rect,one_mul,← sum_boole]
  exact sum_congr rfl (fun v _ => once r _ hx hs)

end Restricted

end Limit

end BeyondBox.Pairs
