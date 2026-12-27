module

public import BeyondBox.TwistCensus.Coordinates
public import Mathlib.Algebra.Squarefree.Basic

/-!
# Exact positive twists on primitive vectors
-/

@[expose] public section

noncomputable section

open Real Finset Filter BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open scoped Classical

namespace BeyondBox.TwistCensus

def D (A B : ℤ) (v : Vec) := (Q A B v).natAbs / (sq A B v)^2

def hh (A B : ℤ) (v : Vec) := canonicalHeight A B (D A B v) (arg v)

structure Valid (A B : ℤ) (v : Vec) : Prop where
  coprime : VPrim v
  pos : 0 < Q A B v

variable {A B : ℤ} {v : Vec} {m d : ℕ}

theorem split_of_eq (hd : Squarefree d) (hm : 0 < m)
    (he : Q A B v = (d : ℤ) * (m : ℤ)^2) : D A B v = d ∧ sq A B v = m := by
  have hs : sq A B v = m := squarePart_eq ⟨hm, d, hd, he⟩
  refine ⟨?_, hs⟩
  rw [D, hs, he, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast]
  exact Nat.mul_div_cancel _ (pow_pos hm _)

namespace Valid

theorem reg (h : Valid A B v) : regular v :=
  ⟨h.coprime, fun e => h.pos.ne' (by simp [Q, e])⟩

theorem split (h : Valid A B v) :
    0 < sq A B v ∧ Squarefree (D A B v) ∧
      Q A B v = (D A B v : ℤ) * (sq A B v : ℤ)^2 := by
  obtain ⟨m, d, he, hd⟩ := exists_sq_mul_squarefree (Q A B v).natAbs
  have hn : (Q A B v).natAbs = d*m^2 := he.symm.trans (mul_comm _ _)
  have hm : 0 < m := Nat.pos_of_ne_zero fun e =>
    (Int.natAbs_pos.mpr h.pos.ne').ne' (by simpa [e] using hn)
  have he' : Q A B v = (d : ℤ) * (m : ℤ)^2 := by
    have ho := congrArg (fun n : ℕ => (n : ℤ)) hn
    simpa [abs_of_pos h.pos] using ho
  obtain ⟨hD,hs⟩ := split_of_eq hd hm he'
  rw [hD,hs]
  exact ⟨hm, hd, he'⟩

lemma dpos (h : Valid A B v) : 0 < D A B v := Nat.pos_of_ne_zero h.split.2.1.ne_zero

lemma dvd (h : Valid A B v) : sq A B v ^ 2 ∣ (Q A B v).natAbs := by
  have he := congrArg Int.natAbs h.split.2.2
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at he
  exact ⟨_, he.trans (mul_comm _ _)⟩

lemma factor (h : Valid A B v) :
    (Q A B v : ℝ) = (D A B v : ℝ) * (sq A B v : ℝ)^2 := by
  exact_mod_cast h.split.2.2

theorem point (h : Valid A B v) :
    ∃ y : ℚ, (D A B v : ℚ) * y^2 = cubic A B (arg v) := by
  let b : ℚ := (arg v).den
  have hb : b ≠ 0 := by unfold b; exact_mod_cast (arg v).den_ne_zero
  have he : b^4 * cubic A B (arg v) = (D A B v : ℚ) * (sq A B v : ℚ)^2 := by
    unfold b
    rw [← rawQ_homogeneous, raw_eq h.reg]
    exact_mod_cast h.split.2.2
  refine ⟨(sq A B v : ℚ) / b^2, ?_⟩
  field_simp
  linarith

theorem lower (h : Valid A B v) (hd : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    log (H v) / 2 - canonicalC A B ≤ hh A B v := by
  obtain ⟨y, hy⟩ := h.point
  rw [H_eq h.reg]
  exact (height_data hd).lower _ h.dpos h.split.2.1 _ y hy

theorem upper (h : Valid A B v) (hd : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    hh A B v ≤ log (H v) / 2 + canonicalC A B := by
  rw [H_eq h.reg]
  exact height_upper hd _ _

end Valid

end BeyondBox.TwistCensus
