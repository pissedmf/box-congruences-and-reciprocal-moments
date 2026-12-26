module

public import BeyondBox.Hyperbola.Mass

/-!
# Cardinality on an interval in one residue class
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Arc Endpoint Hyperbola
open Size hiding row
open scoped Topology

namespace Drift

variable {a h k : ℤ} {q d i j m n u v J : ℕ}
  {A B C L T X Y Z t z x y : ℝ}

theorem line {s : Finset ℕ} (hm : 0 < m) (hX : 0 ≤ X)
    (hc : ∀ v ∈ s, ∀ w ∈ s, (m:ℤ) ∣ (w:ℤ)-v)
    (hh : ∀ v ∈ s, ∀ w ∈ s, (w:ℝ)-v ≤ X) :
    (s.card:ℝ) ≤ 1+X/m := by
  rcases s.eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero]; positivity
  let v := s.min' he
  have hv : v ∈ s := min'_mem _ _
  let f := fun w : ℕ => (w-v)/m
  have hl (w) (hw : w ∈ s) : v ≤ w := min'_le _ _ hw
  have hi (w) (hw : w ∈ s) : f w*m = w-v := by
    apply Nat.div_mul_cancel
    have hu := hc v hv w hw
    rwa [← Int.natCast_sub (hl w hw),Int.natCast_dvd_natCast] at hu
  have hf : s.card ≤ (range (⌊X/m⌋₊+1)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro w hw
      rw [SetLike.mem_coe,mem_range,Nat.lt_succ_iff]
      apply Nat.le_floor
      rw [le_div_iff₀ (by positivity : 0 < (m:ℝ)),← Nat.cast_mul,hi w hw,
        Nat.cast_sub (hl w hw)]
      exact hh v hv w hw
    intro w hw y hy he'
    have hx := hi w hw
    rw [he',hi y hy] at hx
    have := hl w hw
    have := hl y hy
    omega
  rw [card_range] at hf
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hf
  rw [Nat.cast_add,Nat.cast_one] at ht
  linarith [Nat.floor_le (by positivity : (0:ℝ) ≤ X/m)]

theorem along (hq : 0 < q) (ha : IsCoprime a (q:ℤ)) {s : Finset ℕ}
    (hc : ∀ v ∈ s, congr a h q (u,v))
    (hX : 0 ≤ X) (hh : ∀ v ∈ s, ∀ w ∈ s, (w:ℝ)-v ≤ X) :
    (s.card:ℝ) ≤ 1+X*row q u := by
  have hp := Nat.gcd_pos_of_pos_left u hq
  have hd := Nat.gcd_dvd_left q u
  rw [row,show X*((q.gcd u:ℝ)/q) = X/((q/q.gcd u:ℕ):ℝ) by
    rw [Nat.cast_div_charZero hd,div_div_eq_mul_div]; ring]
  apply line (quotient_pos hq hd) hX _ hh
  exact fun v hv w hw => (period hq ha (h:=h) (u:=u) (w:=w) (hc w hw)).mp (hc v hv)

end Drift

end BeyondBox.Pairs
