module

public import BeyondBox.Drift.Average

/-!
# Reordering the grid by divisibility of the moving residue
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

theorem lit_multiple (hd : 0 < d) (p : ℕ × ℕ) (b : ℤ) :
    lit J T t L (d*b) p ↔ b ∈ integers ((t-height T J J p.1 p.2)/d)
      ((t-height T J J p.1 p.2+L)/d) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [mem_integers,Set.mem_Ico,div_le_iff₀ hp,lt_div_iff₀ hp,lit,Set.mem_Ico,
    Int.cast_mul,Int.cast_natCast]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem multiples_at (hd : 0 < d) (ht : 0 ≤ T) (hl : 0 ≤ L) (t : ℝ)
    {p : ℕ × ℕ} (hp : p ∈ mesh J) :
    (∑ h ∈ labels t T L, if (d:ℤ) ∣ h ∧ lit J T t L h p then (1:ℝ) else 0) =
      phi d (t-height T J J p.1 p.2) L := by
  rw [sum_boole,phi_card _ _ hl]
  congr 1
  symm
  apply card_bij (fun b _ => (d:ℤ)*b)
  · intro b hb
    have hh := (lit_multiple hd p b).mpr hb
    exact mem_filter.mpr ⟨label_of_lit ht hp hh,dvd_mul_right _ _,hh⟩
  · intro b _ c _ h
    exact mul_left_cancel₀ (by positivity : (d:ℤ) ≠ 0) h
  intro h hh
  obtain ⟨_,⟨b,rfl⟩,hl⟩ := mem_filter.mp hh
  exact ⟨b,(lit_multiple hd p b).mp hl,rfl⟩

theorem multiples (hd : 0 < d) (ht : 0 ≤ T) (hl : 0 ≤ L) (t : ℝ) (J : ℕ) :
    (∑ h ∈ labels t T L, if (d:ℤ) ∣ h then ((samples J T t L h).card:ℝ) else 0) =
      total J d T t L := by
  unfold total
  rw [sum_congr (s₁:=mesh J) rfl (fun p hp => (multiples_at hd ht hl t hp).symm),
    sum_comm (s:=mesh J)]
  refine sum_congr rfl fun h _ => ?_
  by_cases he : (d:ℤ) ∣ h
  · simp only [he,true_and,ite_true,samples,sum_boole]
  simp [he]

end Drift

end BeyondBox.Pairs
