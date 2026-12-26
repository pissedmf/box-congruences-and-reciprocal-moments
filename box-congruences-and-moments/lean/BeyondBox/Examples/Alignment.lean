module

public import BeyondBox.Examples.Steps

/-!
# Forcing large powers of two in alternating denominators
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

open Hyperbola

namespace Examples

variable {f : ℕ → ℚ} {β : ℝ}

variable {F : Rule}

theorem align_exists (hq : Odd q) (n d : ℕ) :
    ∃ j < 2^(n+1), 2^(n+1) ∣ (4+j)*q+d := by
  let m := 2^(n+1)
  let y := 4*q+d
  have hm : 0 < m := by unfold m; positivity
  have hh : q.Coprime m := (Nat.coprime_two_right.mpr hq).pow_right _
  obtain ⟨j,hj,he⟩ := Nat.exists_mul_mod_eq_of_coprime (y*(m-1)) hh hm.ne'
  have hi : q*j ≡ y*(m-1) [MOD m] := he
  have hd : m ∣ y*(m-1)+y := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hm]; exact dvd_mul_left _ _
  exact ⟨j,hj,by rw [show (4+j)*q+d=q*j+y by unfold y; ring]
                 exact ((hi.add_right y).dvd_iff (dvd_refl m)).mpr hd⟩

def align (n d q : ℕ) := if h : Odd q then (align_exists h n d).choose else 0

theorem align_bound (n d q : ℕ) : align n d q < 2^(n+1) := by
  unfold align
  split
  · rename_i h
    exact (align_exists h n d).choose_spec.1
  positivity

theorem aligned (hq : Odd q) (n d : ℕ) : 2^(n+1) ∣ (4+align n d q)*q+d := by
  rw [align,dite_eq_left hq]
  exact (align_exists hq n d).choose_spec.2

def alternating : Rule := fun n d q =>
  if n%2 = 0 then align n d q else ⌊(q:ℝ)/((n:ℝ)+1)⌋₊

def bot (n : ℕ) := (sequence alternating n).den

theorem incoming (hn : n%2 = 0) (hp : Odd (bot n)) :
    2^(n+1) ∣ bot (n+1) := by
  rw [bot,recurrence,alternating,ite_eq_left hn]
  exact aligned hp _ _

theorem odd_even (i : ℕ) : Odd (bot (2*i)) := by
  induction i with
  | zero => exact ⟨0,rfl⟩
  | succ i ih =>
    have hu := incoming (n:=2*i) (by omega) ih
    have he : Even (bot (2*i+1)) :=
      even_iff_two_dvd.mpr ((dvd_pow_self 2 (by omega : 2*i+1 ≠ 0)).trans hu)
    rw [show 2*(i+1)=2*i+1+1 by ring,bot,recurrence,prev_next]
    exact (he.mul_left _).add_odd ih

theorem powers (i : ℕ) : 2^(2*i+1) ∣ bot (2*i+1) :=
  incoming (by omega) (odd_even i)

end Examples

end Endpoint

end BeyondBox.Pairs
