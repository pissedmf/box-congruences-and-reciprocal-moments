module

public import BeyondBox.Drift.Normalize

/-!
# No overlap between selected residue bands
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

variable {p w : ℕ × ℕ}

variable {α s c δ ρ ε N : ℝ} {P : ℕ → Prop} {r : ℚ}

def eligible (a : ℤ) (q J : ℕ) (T X Y t L : ℝ) (p : ℕ × ℕ) :=
  ∃ h : ℤ, congr a h q p ∧ lit J T t L h (locate J X Y p)

def selected (a : ℤ) (q J : ℕ) (T X Y t L : ℝ) :=
  (domain 0 X 0 Y).filter (eligible a q J T X Y t L)

theorem only_one (hl : L ≤ (q:ℝ)) (he : congr a h q p) (hf : congr a k q p)
    (hi : lit J T t L h w) (hj : lit J T t L k w) : h = k := by
  have hd : (q:ℤ) ∣ h-k := by
    unfold Hyperbola.congr at he hf
    simpa using dvd_sub hf he
  obtain ⟨hi,hj'⟩ := hi
  obtain ⟨hk,hl'⟩ := hj
  have hu : |(h:ℝ)-k| < q := by rw [abs_lt]; constructor <;> linarith
  have hv : |h-k| < (q:ℤ) := by exact_mod_cast hu
  rw [← Int.natCast_natAbs,Int.ofNat_lt] at hv
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hv))

theorem exact_selection (a : ℤ) (t : ℝ) (hx : 0 < X) (hy : 0 < Y)
    (hJ : 0 < J) (ht : 0 < T) (hl : L ≤ (q:ℝ)) :
    actual a q J T X Y t L = (selected a q J T X Y t L).card := by
  unfold actual observed chosen Hyperbola.box selected
  simp only [filter_filter,← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  by_cases he : eligible a q J T X Y t L p
  · rw [ite_eq_left he]
    obtain ⟨h,hc,hi⟩ := he
    rw [sum_eq_single_of_mem h (label_of_lit ht.le (locate_mem hJ hx hy hp) hi)]
    · exact ite_eq_left ⟨hc,hi⟩
    intro k _ hk
    exact ite_eq_right fun he => hk (only_one hl he.1 hc he.2 hi)
  rw [ite_eq_right he]
  exact sum_eq_zero fun h _ => ite_eq_right fun hp => he ⟨h,hp⟩

end Drift

end BeyondBox.Pairs
