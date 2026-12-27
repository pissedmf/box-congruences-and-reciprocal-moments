module

public import BeyondBox.SphereCaps.Form
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# The least denominator and the content of a residue class
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereCaps

/-- A common denominator of a real centre. -/
def Den (c : Vec ℝ) (b : ℕ) : Prop :=
  0 < b ∧ ∃ w : Vec ℤ, ∀ i, (b : ℝ) * c i = w i

/-- A missing denominator is encoded by zero. In the estimate, division
by zero in the field of real numbers then contributes zero. -/
def den (c : Vec ℝ) : ℕ :=
  if h : ∃ b, Den c b then Nat.find h else 0

theorem den_spec {c : Vec ℝ} (h : ∃ b, Den c b) : Den c (den c) := by
  rw [den,dite_eq_left h]
  exact Nat.find_spec h

theorem den_min {c : Vec ℝ} {b : ℕ} (h : Den c b) : den c ≤ b := by
  rw [den,dite_eq_left (show ∃ b, Den c b from ⟨b,h⟩)]
  exact Nat.find_min' _ h

theorem den_rat (c : Vec ℚ) : ∃ b, Den (fun i => (c i : ℝ)) b := by
  let b := ∏ i, (c i).den
  have hb : 0 < b := prod_pos fun _ _ => Rat.den_pos _
  refine ⟨b,hb,?_⟩
  have h (i) : ∃ n : ℤ, (b : ℝ) * (c i : ℝ) = n := by
    obtain ⟨k,hk⟩ : (c i).den ∣ b := dvd_prod_of_mem (fun j => (c j).den) (mem_univ i)
    refine ⟨(c i).num * k,?_⟩
    have he : ((c i).den : ℝ) * (c i : ℝ) = (c i).num := by
      exact_mod_cast Rat.den_mul_eq_num (c i)
    rw [hk,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,← he]
    ring
  exact Classical.skolem.mp h

def content {ι : Type} [Fintype ι] (x : ι → ℤ) : ℕ :=
  univ.gcd fun i => (x i).natAbs

theorem dvd_content {ι : Type} [Fintype ι] {x : ι → ℤ} {m : ℕ} :
    m ∣ content x ↔ ∀ i, (m : ℤ) ∣ x i := by
  simp [content,Finset.dvd_gcd_iff,← Int.natAbs_dvd_natAbs]

theorem content_dvd {ι : Type} [Fintype ι] (x : ι → ℤ) (i : ι) :
    (content x : ℤ) ∣ x i := dvd_content.mp (dvd_refl _) i

def common (b : ℕ) (w : Vec ℤ) := Nat.gcd b (content w)

theorem common_dvd (b : ℕ) (w : Vec ℤ) : common b w ∣ b := Nat.gcd_dvd_left _ _

theorem common_pos {b : ℕ} (hb : 0 < b) (w : Vec ℤ) : 0 < common b w :=
  Nat.gcd_pos_of_pos_left _ hb

/-- Remove common factors from any integral presentation of the centre. -/
theorem den_mul_common {c : Vec ℝ} {b : ℕ} {w : Vec ℤ}
    (hb : 0 < b) (hw : ∀ i, (b : ℝ) * c i = w i) :
    den c * common b w = b := by
  let u := common b w
  have hu : 0 < u := common_pos hb w
  obtain ⟨d,hd⟩ := common_dvd b w
  have hwd (i) : (u : ℤ) ∣ w i := dvd_content.mp (Nat.gcd_dvd_right b (content w)) i
  choose v hv using hwd
  have hden : Den c d := by
    refine ⟨by by_contra! h; have hz := Nat.eq_zero_of_le_zero h; simp [hz] at hd; omega,v,?_⟩
    intro i
    have he := hw i
    rw [hd,hv,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_assoc] at he
    exact mul_left_cancel₀ (show (u : ℝ) ≠ 0 by positivity) he
  have hdd := den_min hden
  apply le_antisymm
  · exact (Nat.mul_le_mul_right _ hdd).trans (le_of_eq ((mul_comm d _).trans hd.symm))
  obtain ⟨hb',z,hz⟩ := den_spec ⟨d,hden⟩
  have he (i) : (b : ℤ) ∣ (den c : ℤ) * w i := by
    refine ⟨z i,?_⟩
    suffices (den c : ℝ) * w i = (b : ℝ) * z i by exact_mod_cast this
    rw [← hw,← hz]
    ring
  have hdv : b ∣ den c * content w := by
    unfold content
    rw [← show normalize (den c) = den c by simp,← Finset.gcd_mul_left]
    apply Finset.dvd_gcd
    intro i _
    have h := Int.natAbs_dvd_natAbs.mpr (he i)
    simpa [Int.natAbs_mul] using h
  have hm : b ∣ den c * common b w := by
    rw [common,← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left b (den c)) hdv
  exact Nat.le_of_dvd (Nat.mul_pos hb' hu) hm

theorem lowest {c : Vec ℝ} {w : Vec ℤ}
    (hb : 0 < den c) (hw : ∀ i, (den c : ℝ) * c i = w i) :
    Nat.Coprime (den c) (content w) :=
  Nat.eq_of_mul_eq_mul_left hb (by simpa only [mul_one,common] using den_mul_common hb hw)

end BeyondBox.SphereCaps
