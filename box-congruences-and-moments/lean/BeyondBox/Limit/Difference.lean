module

public import BeyondBox.Limit.Parity

/-!
# Exact correspondence with pairs of positive indices in increasing order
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

def pairs (P : ℕ → Prop) (N : ℕ) :=
  ((segmentN N) ×ˢ (segmentN N)).filter (fun v => v.1 < v.2 ∧ P (v.2^2-v.1^2))

theorem mem_pairs : (m,n) ∈ pairs P i ↔ 0 < m ∧ m < n ∧ n ≤ i ∧ P (n^2-m^2) := by
  simp only [pairs,mem_filter,mem_product,segmentN,mem_Icc]
  grind

theorem mem_equal (h : 0 < n) :
    (i,j) ∈ equal P n ↔ 0 < i ∧ i < j ∧ i+j ≤ 2*n ∧ i%2 = j%2 ∧ P (i*j) := by
  have hp : (0:ℝ) < n := by exact_mod_cast h
  rw [equal,mem_filter,tri,uncap area hp]
  have hh : triangle (i/n) (j/n) ↔ i < j ∧ i+j ≤ 2*n := by
    rw [triangle,div_lt_div_iff_of_pos_right hp,← add_div,div_le_iff₀ hp]
    norm_cast
  rw [hh]
  grind

theorem diff {m n : ℕ} (h : m < n) : n^2-m^2 = (n-m)*(n+m) := by
  apply Nat.sub_eq_of_eq_add
  rw [show (n-m)*(n+m)+m^2 = n^2 by
    have hh := Nat.sub_add_cancel h.le
    nlinarith [congrArg (fun x => x*(n+m)) hh]]

theorem bijection (P : ℕ → Prop) (h : 0 < n) :
    (pairs P n).card = (equal P n).card := by
  refine card_bij (fun v _ => (v.2-v.1,v.2+v.1)) ?_ ?_ ?_
  · rintro ⟨i,j⟩ hv
    obtain ⟨hi,hj,hn,hp⟩ := mem_pairs.mp hv
    rw [diff hj] at hp
    dsimp
    rw [mem_equal h]
    exact ⟨by omega,by omega,by omega,by omega,hp⟩
  · rintro ⟨i,j⟩ hv ⟨i',j'⟩ hw he
    obtain ⟨hi,hj,_,_⟩ := mem_pairs.mp hv
    obtain ⟨hi',hj',_,_⟩ := mem_pairs.mp hw
    simp only [Prod.mk.injEq] at he ⊢
    omega
  rintro ⟨i,j⟩ hv
  obtain ⟨hi,hj,hn,he,hp⟩ := (mem_equal h).mp hv
  have hh : (j-i)/2 < (i+j)/2 := by omega
  have hl : (i+j)/2 - (j-i)/2 = i := by omega
  have hu : (i+j)/2 + (j-i)/2 = j := by omega
  refine ⟨((j-i)/2,(i+j)/2),mem_pairs.mpr ⟨by omega,hh,by omega,?_⟩,Prod.ext hl hu⟩
  rw [diff hh,hl,hu]
  exact hp

end Limit

end BeyondBox.Pairs
