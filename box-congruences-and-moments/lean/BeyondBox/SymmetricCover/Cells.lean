module

public import BeyondBox.SymmetricCover.Mass
public import BeyondBox.SymmetricCover.ThreeTail

/-!
# Residue and exact-contact cells for the wild cubic
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {R : Type*} [CommRing R] {p t c r : R} {k m h l : ℕ}

/-- A unit c in the normalized branch coordinate, subject to a residue test. -/
def cell (p : R) (k : ℕ) (P : R → Prop) : Set R :=
  {t | ∃ c, ¬p ∣ c ∧ t ^ 2 - 1 = p ^ k * c ∧ P c}

theorem residue_cell (hr : ¬p ∣ r) (hm : 0 < m) :
    cell p k (fun c => p ^ m ∣ c - r) = circle p (p ^ k * r) (k + m) := by
  ext t
  change (∃ c, ¬p ∣ c ∧ t ^ 2 - 1 = p ^ k * c ∧ p ^ m ∣ c - r) ↔
    p ^ (k + m) ∣ t ^ 2 - 1 - p ^ k * r
  rw [pow_add]
  constructor
  · rintro ⟨c, -, he, d, hd⟩
    exact ⟨d, by rw [he, ← mul_sub, hd, mul_assoc]⟩
  · rintro ⟨d, hd⟩
    have hp : p ∣ p ^ m * d := dvd_mul_of_dvd_left (dvd_pow_self _ hm.ne') _
    refine ⟨r + p ^ m * d, ?_, by linear_combination hd, d, by ring⟩
    rwa [dvd_add_left hp]

variable [IsDomain R]

omit [IsDomain R] in
theorem level_cell (hr : ¬p ∣ r) (hm : 0 < m) :
    cell p k (fun c => Level p (c - r) m) = shell p (p ^ k * r) (k + m) := by
  ext t
  change (∃ c, ¬p ∣ c ∧ t ^ 2 - 1 = p ^ k * c ∧ Level p (c - r) m) ↔
    Level p (t ^ 2 - 1 - p ^ k * r) (k + m)
  constructor
  · rintro ⟨c, -, he, hl⟩
    rw [he, ← mul_sub]
    exact hl.add_power k
  · intro hl
    obtain ⟨u, hu, he⟩ := hl
    rw [pow_add] at he
    have hd : p ∣ p ^ m * u := dvd_mul_of_dvd_left (dvd_pow_self _ hm.ne') _
    refine ⟨r + p ^ m * u, ?_, by linear_combination he, u, hu, by ring⟩
    rwa [dvd_add_left hd]

omit [IsDomain R] in
theorem deep_cell (hp : Prime (3 : R)) (hr : 4 * r = 1) (hl : 0 < l) :
    cell 3 3 (fun c => Level 3 (4 * c - 1) l) = shell 3 (3 ^ 3 * r) (3 + l) := by
  have hu : ¬(3 : R) ∣ r := fun e => hp.not_dvd_one
    (by rw [← hr]; exact dvd_mul_of_dvd_right e _)
  rw [← level_cell hu hl]
  have h₄ : ¬(3 : R) ∣ 4 := fun e => hp.not_dvd_one
    (by rw [← hr]; exact dvd_mul_of_dvd_left e _)
  have he (c : R) : Level 3 (4 * c - 1) l ↔ Level 3 (c - r) l := by
    constructor
    · intro e
      rw [show c - r = r * (4 * c - 1) by linear_combination -c * hr]
      exact e.mul_unit hp hu
    · intro e
      rw [show 4 * c - 1 = 4 * (c - r) by linear_combination hr]
      exact e.mul_unit hp h₄
  simp only [cell, he]

def liftRep (r : R) (h : ℕ) := r + 3 * ((if h = 1 then 2 else 0 : Fin 3).val : R)

omit [IsDomain R] in
theorem liftRep_unit (hp : Prime (3 : R)) (hr : r ^ 2 = 1) (h : ℕ) :
    ¬(3 : R) ∣ liftRep r h := by
  rw [liftRep, dvd_add_left (dvd_mul_right _ _)]
  intro e
  exact hp.not_dvd_one (by rw [← hr]; exact dvd_trans e (dvd_pow_self _ (by decide)))

theorem exceptional_iff (hp : Prime (3 : R)) (hr : r ^ 2 = 1) (hh : 0 < h) :
    (3 : R) ^ 2 ∣ r - (1 + 3 ^ h * r) * c ↔ 3 ^ 2 ∣ c - liftRep r h := by
  have hl : (3 : R) ^ 2 ∣ r - (1 + 3 ^ h * r) * liftRep r h :=
    (exceptional_lift hp hr hh _).mpr rfl
  have hu : ¬(3 : R) ∣ 1 + 3 ^ h * r := by
    rw [dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self _ hh.ne') _)]
    exact hp.not_dvd_one
  rw [← dvd_sub_right hl, show r - (1 + 3 ^ h * r) * liftRep r h -
    (r - (1 + 3 ^ h * r) * c) = (c - liftRep r h) * (1 + 3 ^ h * r) by ring]
  exact prime_pow_cancel hp hu

theorem exceptional_cell (hp : Prime (3 : R)) (hr : r ^ 2 = 1) (hh : 0 < h) :
    cell 3 k (fun c => 3 ^ 2 ∣ r - (1 + 3 ^ h * r) * c) =
      circle 3 (3 ^ k * liftRep r h) (k + 2) := by
  rw [← residue_cell (liftRep_unit hp hr h) (by decide : 0 < 2)]
  simp only [cell, exceptional_iff hp hr hh]

theorem exceptional_subset (hp : Prime (3 : R)) (hr : r ^ 2 = 1) (hh : 0 < h) :
    cell 3 k (fun c => 3 ^ 2 ∣ r - (1 + 3 ^ h * r) * c) ⊆
      cell 3 k (fun c => 3 ^ 1 ∣ c - r) := by
  rintro t ⟨c, hc, he, hl⟩
  have hd := (exceptional_iff hp hr hh).mp hl
  refine ⟨c, hc, he, ?_⟩
  change (3 : R) ^ 1 ∣ c - r
  rw [pow_one, show c - r = c - liftRep r h + (liftRep r h - r) by ring]
  exact dvd_add (dvd_trans (dvd_pow_self _ (by decide)) hd)
    (by rw [liftRep, add_sub_cancel_left]; exact dvd_mul_right _ _)

end BeyondBox.SymmetricCover
