module

public import BeyondBox.SymmetricCover.Cells
public import Mathlib.Tactic.Linarith

/-!
# The one-third exceptional lift and the deep ternary cells
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {R : Type*} [CommRing R] {p c r t : R} {k h l : ℕ}

def residueAt (k : ℕ) (r : R) := cell 3 k (fun c => 3 ^ 1 ∣ c - r)

def specialAt (h : ℕ) (r : R) :=
  cell 3 (3 * h) (fun c => 3 ^ 2 ∣ r - (1 + 3 ^ h * r) * c)

def contactAt (R : Type*) [CommRing R] (l : ℕ) :=
  cell (3 : R) 3 (fun c => Level 3 (4 * c - 1) l)

theorem cell_shell {P : R → Prop} : cell p k P ⊆ shell p 0 k := by
  rintro x ⟨c, hc, he, -⟩
  exact ⟨c, hc, by rw [sub_zero, he]⟩

theorem cell_criterion [IsDomain R] (hp : Prime p) (hc : ¬p ∣ c)
    (he : t ^ 2 - 1 = p ^ k * c) (P : R → Prop) :
    t ∈ cell p k P ↔ P c := by
  constructor
  · rintro ⟨d, -, h, hd⟩
    exact mul_left_cancel₀ (pow_ne_zero k hp.ne_zero) (h.symm.trans he) ▸ hd
  · exact fun hd => ⟨c, hc, he, hd⟩

theorem residue_unit (hp : Prime (3 : R)) (hr : r ^ 2 = 1) : ¬(3 : R) ∣ r := by
  intro e
  exact hp.not_dvd_one (by rw [← hr]; exact dvd_trans e (dvd_pow_self _ (by decide)))

variable [IsDomain R] (M : BallLaw (3 : R) 3) (hp : Prime (3 : R))
  (hu : ∀ z : R, ¬(3 : R) ∣ z → IsUnit z)

include hp hu

theorem ternary_shell (hk : 0 < k) : Cylinder (3 : R) (shell 3 0 k) ∧
    (2 / 3 : ℝ) * M.mass (shell 3 0 k) = 8 / 9 * (3⁻¹ : ℝ) ^ k := by
  have h2 := prime_three_not_two hp
  refine ⟨?_, (ternary_masses M hp hu h2 0 hk 0).1⟩
  rw [shell_eq hp]
  exact (circle_mass M hp hu h2 (dvd_zero _) hk).1.diff
    (circle_mass M hp hu h2 (dvd_zero _) (Nat.succ_pos k)).1

theorem residue_mass (hr : r ^ 2 = 1) (hk : 0 < k) :
    Cylinder (3 : R) (residueAt k r) ∧
    (2 / 3 : ℝ) * M.mass (residueAt k r) = 4 / 9 * (3⁻¹ : ℝ) ^ k := by
  have h2 := prime_three_not_two hp
  have hd : (3 : R) ∣ 3 ^ k * r := dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') _
  obtain ⟨he, hf, -⟩ := ternary_masses M hp hu h2 r hk 0
  rw [residueAt, residue_cell (residue_unit hp hr) (by decide : 0 < 1), hf]
  exact ⟨(circle_mass M hp hu h2 hd (Nat.succ_pos k)).1, by linarith⟩

theorem lift_mass (hr : r ^ 2 = 1) (hh : 0 < h) :
    Cylinder (3 : R) (specialAt h r) ∧
    (2 / 3 : ℝ) * M.mass (specialAt h r) = 4 / 27 * (3⁻¹ : ℝ) ^ (3 * h) := by
  have hk : 0 < 3 * h := by omega
  have h2 := prime_three_not_two hp
  have hd : (3 : R) ∣ 3 ^ (3 * h) * liftRep r h :=
    dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') _
  obtain ⟨he, -, hf, -⟩ := ternary_masses M hp hu h2 (liftRep r h) hk 0
  rw [specialAt, exceptional_cell hp hr hh, hf]
  exact ⟨(circle_mass M hp hu h2 hd (by omega : 0 < 3 * h + 2)).1, by linarith⟩

theorem ordinary_mass (hr : r ^ 2 = 1) (hh : 0 < h) :
    Cylinder (3 : R) (residueAt (3 * h) r \ specialAt h r) ∧
    (2 / 3 : ℝ) * M.mass (residueAt (3 * h) r \ specialAt h r) =
      8 / 27 * (3⁻¹ : ℝ) ^ (3 * h) := by
  obtain ⟨ha, he⟩ := residue_mass M hp hu hr (by omega : 0 < 3 * h)
  obtain ⟨hb, hf⟩ := lift_mass M hp hu hr hh
  rw [M.diff ha hb (exceptional_subset hp hr hh)]
  exact ⟨ha.diff hb, by linarith⟩

theorem contact_mass (hl : 0 < l) :
    Cylinder (3 : R) (contactAt R l) ∧
    (2 / 3 : ℝ) * M.mass (contactAt R l) = 8 / 9 * (3⁻¹ : ℝ) ^ (3 + l) := by
  have h₂ := prime_three_not_two hp
  have h₄ : ¬(3 : R) ∣ 4 := by
    intro e
    exact hp.not_dvd_one (by rw [show (1 : R) = 4 - 3 by ring]; exact dvd_sub e (dvd_refl _))
  obtain ⟨r, hr⟩ := ((hu 4 h₄).dvd : (4 : R) ∣ 1)
  have hd : (3 : R) ∣ 3 ^ 3 * r := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  obtain ⟨he, -, -, hf⟩ := ternary_masses M hp hu h₂ r (by decide : 0 < 3) l
  rw [contactAt, deep_cell hp hr.symm hl, hf, pow_add]
  constructor
  · rw [shell_eq hp]
    exact (circle_mass M hp hu h₂ hd (by omega : 0 < 3 + l)).1.diff
      (circle_mass M hp hu h₂ hd (by omega : 0 < 3 + l + 1)).1
  · rw [← mul_assoc, he, mul_assoc]

end BeyondBox.SymmetricCover
