module

public import BeyondBox.ModularMoment.Squares

/-!
# A rectangle tiled by translates of a fixed square
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open Hyperbola
open scoped Topology

variable {a c : ℤ} {q H : ℕ} {ρ e : ℝ}

theorem split_x (u v m n k : ℕ) :
    rect a c q u v (m+n) k = rect a c q u v m k + rect a c q (u+m) v n k := by
  have hd : Disjoint (points a c q u v m k) (points a c q (u+m) v n k) := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ hx hy
    exact (mem_points.mp hy).1.1.not_ge (mem_points.mp hx).1.2
  have hs : points a c q u v (m+n) k =
      points a c q u v m k ∪ points a c q (u+m) v n k := by
    ext ⟨i,j⟩
    simp only [mem_points,mem_union]
    constructor
    · rintro ⟨⟨hi,hj⟩,h⟩
      by_cases hx : i ≤ u+m
      · exact Or.inl ⟨⟨hi,hx⟩,h⟩
      exact Or.inr ⟨⟨by omega,by omega⟩,h⟩
    rintro (⟨⟨hi,hj⟩,h⟩|⟨⟨hi,hj⟩,h⟩) <;> exact ⟨⟨by omega,by omega⟩,h⟩
  rw [rect,hs,card_union_of_disjoint hd,Nat.cast_add]
  rfl

theorem transpose (u v m n : ℕ) : rect a c q u v m n = rect a c q v u n m := by
  have hs (i j : ℕ) :
      (i,j) ∈ points a c q u v m n ↔ (j,i) ∈ points a c q v u n m := by
    rw [mem_points,mem_points,and_left_comm]
    simp only [Hyperbola.congr,mul_right_comm a (i:ℤ)]
  unfold rect
  congr 1
  apply card_bij (fun p _ => p.swap)
  · rintro ⟨i,j⟩ hx
    exact (hs i j).mp hx
  · exact fun _ _ _ _ h => Prod.swap_injective h
  · rintro ⟨i,j⟩ hx
    exact ⟨(j,i),(hs j i).mpr hx,rfl⟩

def Relative (a c : ℤ) (q : ℕ) (ρ e : ℝ) (u v X Y : ℕ) :=
  |rect a c q u v X Y - (X:ℝ)*Y*ρ| ≤ e*X*Y/q

theorem Relative.flip {u v X Y : ℕ} (h : Relative a c q ρ e u v X Y) :
    Relative a c q ρ e v u Y X := by
  unfold Relative
  rw [transpose, mul_comm (Y:ℝ) X, mul_right_comm e]
  exact h

theorem tile_x {m k : ℕ} (h : ∀ u v, Relative a c q ρ e u v m k)
    (r u v : ℕ) : Relative a c q ρ e u v (r*m) k := by
  induction r with
  | zero => simp [Relative,rect,points]
  | succ r ih =>
    unfold Relative at ih ⊢
    rw [Nat.succ_mul,split_x,Nat.cast_add,add_mul,add_mul,mul_add,add_mul,add_div]
    have ht := h (u+r*m) v
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add ih ht)

theorem tile_grid (h : ∀ u v, Relative a c q ρ e u v H H) (r s : ℕ) :
    Relative a c q ρ e 0 0 (r*H) (s*H) :=
  (tile_x (fun u v => (tile_x h r v u).flip) s 0 0).flip

end BeyondBox.ModularMoment.Pair
