module

public import BeyondBox.Centers.Depth

/-!
# A second short-vector argument bounds the number of exceptional frequencies
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Centers

variable {α θ μ A B C L U V X Y W p s u y x t β δ ε κ K a b : ℝ}
variable {d h i j k m n q w N M R D T E : ℕ}

def large (α : ℝ) (m N E : ℕ) :=
  (segmentN m).filter fun h : ℕ => E ≤ depth (α*h) N

def thin (α : ℝ) (m N E : ℕ) :=
  hits α (-4/((N:ℝ)*E)) (8/(N*(E:ℝ))) ⌊m*(N:ℝ)/E⌋₊

theorem thin_data (hN : 0 < N) (he : 0 < E) (hd : d ∈ thin α m N E) :
    0 < d ∧ (d:ℝ) ≤ m*(N:ℝ)/E ∧ ∃ z : ℤ, |α*d-z| ≤ 8/(N*(E:ℝ)) := by
  obtain ⟨hh,z,hz,hz'⟩ := mem_filter.mp hd
  have hu : (0:ℝ) ≤ 1/(N*(E:ℝ)) := by positivity
  refine ⟨(seg.mp hh).1,(Nat.cast_le.mpr (seg.mp hh).2).trans
    (Nat.floor_le (by positivity)),z,?_⟩
  rw [abs_le]
  simp only [div_eq_mul_inv] at hz hz' hu ⊢
  constructor <;> linarith

theorem into_thin (hN : 0 < N) (he : 0 < E) (hh : h ∈ large α m N E) :
    ∃ d ∈ thin α m N E, h ∈ d.divisors := by
  obtain ⟨hh,hb⟩ := mem_filter.mp hh
  obtain ⟨hp,hm⟩ := seg.mp hh
  obtain ⟨d,hd,hl,z,hz⟩ := shallow he hb
  have ht := Nat.mul_pos hp hd
  refine ⟨h*d,mem_filter.mpr ⟨seg.mpr ⟨ht,Nat.le_floor ?_⟩,z,?_⟩,
    Nat.mem_divisors.mpr ⟨dvd_mul_right ..,ht.ne'⟩⟩
  · rw [Nat.cast_mul,mul_div_assoc]
    gcongr
  · rw [Nat.cast_mul,← mul_assoc]
    have hu : (0:ℝ) < 1/(N*(E:ℝ)) := by positivity
    rw [Set.mem_Ico]
    simp only [div_eq_mul_inv] at hz hu ⊢
    constructor <;> linarith [abs_le.mp hz]

structure Loss (m N : ℕ) (B : ℝ) : Prop where
  one : 1 ≤ B
  divisors : ∀ d : ℕ, 0 < d → d ≤ m*N → (d.divisors.card:ℝ) ≤ B

theorem reduce (hN : 0 < N) (he : 0 < E) (h : Loss m N B) (α : ℝ) :
    ((large α m N E).card:ℝ) ≤ (thin α m N E).card*B := by
  have hs : large α m N E ⊆ (thin α m N E).biUnion Nat.divisors := by
    intro j hj
    exact mem_biUnion.mpr (into_thin hN he hj)
  have ha := (card_le_card hs).trans card_biUnion_le
  refine (Nat.cast_le (α:=ℝ) |>.mpr ha).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (g:=fun _ => B) ?_).trans_eq (by rw [sum_const,nsmul_eq_mul])
  intro d hd
  obtain ⟨hp,hl,_⟩ := thin_data hN he hd
  have ht : (1:ℝ) ≤ E := by exact_mod_cast he
  have hm := hl.trans (div_le_self (by positivity) ht)
  exact h.divisors _ hp (by exact_mod_cast hm)

theorem large_limit (ha : Quality α θ A) (hm : 0 < m) (hN : 0 < N)
    (he : 0 < E) (h : (large α m N E).Nonempty) : 2*(E:ℝ) ≤ cap θ A m N := by
  obtain ⟨_,hh⟩ := h
  obtain ⟨_,hd,_⟩ := into_thin hN he hh
  obtain ⟨hp,hl,_,hz⟩ := thin_data hN he hd
  exact ha.restrict hm hN (by positivity) hp hl hz

end Centers

end BeyondBox.Pairs
