module

public import BeyondBox.Limit.Conjecture

/-!
# A centered arc as a short interval of integer residues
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

def residues (r : ℚ) (s X : ℝ) :=
  Icc (-⌊s*r.den/X⌋) ⌊s*r.den/X⌋

def congruent (r : ℚ) (w : ℕ) (k : ℤ) := r.num * w ≡ k [ZMOD (r.den:ℤ)]

theorem bounds : k ∈ residues r s X ↔ |(k:ℝ)| ≤ s*r.den/X := by
  rw [residues,mem_Icc,neg_le,Int.le_floor,Int.le_floor,Int.cast_neg,abs_le]
  constructor <;> intro <;> constructor <;> linarith

theorem unique (hx : 0 < X) (hs : 2*s < X)
    (hk : k ∈ residues r s X) (hz : z ∈ residues r s X)
    (ha : congruent r w k) (hb : congruent r w z) : k = z := by
  have hd := Int.modEq_iff_dvd.mp (Int.ModEq.trans (Int.ModEq.symm ha) hb)
  have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have he : |(z:ℝ) - k| < r.den := by
    have hu : s*r.den/X+s*r.den/X < (r.den:ℝ) := by
      rw [← add_div,div_lt_iff₀ hx]
      linarith [mul_lt_mul_of_pos_right hs hp]
    exact (abs_sub _ _).trans_lt ((add_le_add (bounds.mp hz) (bounds.mp hk)).trans_lt hu)
  have ht : (z-k).natAbs < (r.den:ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    have hi : ((z-k).natAbs:ℝ) < r.den := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub]
      exact he
    exact_mod_cast hi
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd ht)).symm

theorem correspondence :
    closed r (-(s/X)) (2*s/X) w ↔ ∃ k ∈ residues r s X, congruent r w k := by
  have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have he (z : ℤ) : (r:ℝ)*w-z ∈ Set.Icc (-(s/X)) (-(s/X)+2*s/X) ↔
      Arc.grid r w z ∈ residues r s X := by
    rw [bounds,Set.mem_Icc,show -(s/X)+2*s/X=s/X by ring,← abs_le,
      show ((Arc.grid r w z:ℤ):ℝ) = ((r:ℝ)*w-z)*r.den by
        rw [Arc.grid,Rat.cast_def]; push_cast; field_simp,
      abs_mul,abs_of_pos hp,← div_mul_eq_mul_div,mul_le_mul_iff_left₀ hp]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨_,(he z).mp hz,Int.modEq_iff_dvd.mpr ⟨-z,?_⟩⟩
    unfold Arc.grid; ring
  rintro ⟨k,hk,hc⟩
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp (Int.ModEq.symm hc)
  exact ⟨z,(he z).mpr (by rwa [show Arc.grid r w z=k by unfold Arc.grid; linarith])⟩

end Restricted

end Limit

end BeyondBox.Pairs
