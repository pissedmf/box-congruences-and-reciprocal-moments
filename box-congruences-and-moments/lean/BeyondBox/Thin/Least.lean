module

public import BeyondBox.Tail.Rows

/-!
# Least eligible prime and the range left free of primes
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

def least (S : Finset ℕ) (w : ℕ) :=
  if h : present S w then Nat.find h else 1

theorem chosen {S : Finset ℕ} (h : present S n) : least S n ∈ S ∧ least S n ∣ n := by
  rw [least,dite_eq_left h]
  exact Nat.find_spec h

theorem minimal {S : Finset ℕ} (h : present S n) (hp : p ∈ S) (hd : p ∣ n) :
    least S n ≤ p := by
  rw [least,dite_eq_left h]
  exact Nat.find_min' h ⟨hp,hd⟩

def index (U V : ℝ) (n : ℕ) :=
  ⌊log (least (segment U V) n) - U⌋₊

theorem position (h : present (segment U V) n) (hu : 0 ≤ U) :
    let p := least (segment U V) n
    let i := index U V n
    i ∈ range ⌈V⌉₊ ∧ U+i ≤ V ∧ exp (U+i) ≤ p ∧ (p:ℝ) ≤ 3*exp (U+i) ∧
      ¬ present (segment U (U+i)) n := by
  intro p i
  obtain ⟨hp,hl,hr⟩ := mem_segment.mp (chosen h).1
  change log p < V at hr
  have ht : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have ha : U+i ≤ log p := by
    have hd : (i:ℝ) ≤ log p-U := Nat.floor_le (sub_nonneg.mpr hl)
    linarith
  have hb : log p < U+i+1 := by
    have he : log p-U < i+1 := Nat.lt_floor_add_one _
    linarith
  refine ⟨mem_range.mpr (Nat.lt_ceil.mpr (by linarith)),by linarith,
    (le_log_iff_exp_le ht).mp ha,?_,?_⟩
  · have he := (log_lt_iff_lt_exp ht).mp hb
    rw [exp_add,mul_comm] at he
    exact he.le.trans (mul_le_mul_of_nonneg_right (by linarith [exp_one_lt_d9]) (exp_pos _).le)
  rintro ⟨q,hq,hd⟩
  obtain ⟨h₁,h₂,h₃⟩ := mem_segment.mp hq
  have he : (p:ℝ) ≤ q := Nat.cast_le.mpr
    (minimal h (mem_segment.mpr ⟨h₁,h₂,by linarith⟩) hd)
  linarith [log_le_log ht he]

theorem inherit_absence {S : Finset ℕ} (h : ¬ present S n) (hd : i ∣ n) :
    ¬ present S i := fun ⟨p,hp,h'⟩ => h ⟨p,hp,h'.trans hd⟩

end Thin

end BeyondBox.Pairs
