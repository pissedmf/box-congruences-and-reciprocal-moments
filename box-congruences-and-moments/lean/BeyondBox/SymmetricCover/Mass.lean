module

public import BeyondBox.SymmetricCover.DyadicTubes
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Local masses and conditional lift probabilities
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {R : Type*} [CommRing R] {p b : R} {n : ℕ}

/-- Only sets generated from congruence classes enter the calculation. -/
inductive Cylinder (p : R) : Set R → Prop
  | residue (x : R) (n : ℕ) : Cylinder p (ball p x n)
  | union {s t : Set R} : Cylinder p s → Cylinder p t → Cylinder p (s ∪ t)
  | diff {s t : Set R} : Cylinder p s → Cylinder p t → Cylinder p (s \ t)

/-- Normalized additive Haar measure, restricted to the cylinder algebra. -/
structure BallLaw (p : R) (q : ℝ) where
  mass : Set R → ℝ
  residue : ∀ x n, mass (ball p x n) = (q⁻¹) ^ n
  additive : ∀ s t, Cylinder p s → Cylinder p t → Disjoint s t →
    mass (s ∪ t) = mass s + mass t

theorem BallLaw.diff {q : ℝ} (M : BallLaw p q) {s t : Set R} (hs : Cylinder p s)
    (ht : Cylinder p t) (h : t ⊆ s) : M.mass (s \ t) = M.mass s - M.mass t := by
  have e := M.additive _ _ (hs.diff ht) ht disjoint_sdiff_left
  rw [sdiff_union_of_subset h] at e
  exact eq_sub_of_add_eq e.symm

def shell (p b : R) (n : ℕ) := {t | Level p (t ^ 2 - 1 - b) n}

variable [IsDomain R]

theorem shell_eq (hp : Prime p) (b : R) (n : ℕ) :
    shell p b n = circle p b n \ circle p b (n + 1) := by
  ext t
  exact level_iff hp

theorem circle_mass {q : ℝ} (M : BallLaw p q) (hp : Prime p)
    (hu : ∀ z : R, ¬p ∣ z → IsUnit z)
    (hp2 : ¬p ∣ (2 : R)) (hb : p ∣ b) (hn : 0 < n) :
    Cylinder p (circle p b n) ∧ M.mass (circle p b n) = 2 * (q⁻¹) ^ n := by
  obtain ⟨x, he, hd⟩ := circle_decomposition hp hu hp2 hb hn
  rw [he, M.additive _ _ (.residue _ _) (.residue _ _) hd, M.residue, M.residue, two_mul]
  exact ⟨.union (.residue _ _) (.residue _ _), rfl⟩

theorem shell_mass {q : ℝ} (M : BallLaw p q) (hp : Prime p)
    (hu : ∀ z : R, ¬p ∣ z → IsUnit z)
    (hp2 : ¬p ∣ (2 : R)) (hb : p ∣ b) (hn : 0 < n) :
    M.mass (shell p b n) = 2 * (1 - q⁻¹) * (q⁻¹) ^ n := by
  obtain ⟨h₁, e₁⟩ := circle_mass M hp hu hp2 hb hn
  obtain ⟨h₂, e₂⟩ := circle_mass M hp hu hp2 hb (Nat.succ_pos n)
  rw [shell_eq hp, M.diff h₁ h₂ (fun _ h => dvd_trans (pow_dvd_pow _ (by omega)) h),
    e₁, e₂, pow_succ]
  ring

theorem dyadic_mass (M : BallLaw (2 : R) 2) (hp : Prime (2 : R)) (hn : 2 ≤ n) :
    (1 / 2 : ℝ) * M.mass (shell 2 0 (n + 1)) = (2⁻¹ : ℝ) ^ (n + 1) := by
  have aux (k : ℕ) (hk : 2 ≤ k) :
      Cylinder (2 : R) (circle 2 0 (k + 1)) ∧
        M.mass (circle 2 0 (k + 1)) = 2 * (2⁻¹ : ℝ) ^ k := by
    obtain ⟨he, hd⟩ := dyadic_decomposition hp hk
    rw [he, M.additive _ _ (.residue _ _) (.residue _ _) hd, M.residue, M.residue, two_mul]
    exact ⟨.union (.residue _ _) (.residue _ _), rfl⟩
  obtain ⟨h₁, e₁⟩ := aux n hn
  obtain ⟨h₂, e₂⟩ := aux (n + 1) (by omega)
  rw [shell_eq hp, M.diff h₁ h₂ (fun _ h => dvd_trans (pow_dvd_pow _ (by omega)) h),
    e₁, e₂, pow_succ]
  ring

theorem ternary_masses (M : BallLaw (3 : R) 3) (hp : Prime (3 : R))
    (hu : ∀ z : R, ¬(3 : R) ∣ z → IsUnit z) (hp2 : ¬(3 : R) ∣ 2)
    (c : R) (hn : 0 < n) (l : ℕ) :
    (2 / 3 : ℝ) * M.mass (shell 3 0 n) = 8 / 9 * (3⁻¹ : ℝ) ^ n ∧
    M.mass (circle 3 (3 ^ n * c) (n + 1)) = M.mass (shell 3 0 n) / 2 ∧
    M.mass (circle 3 (3 ^ n * c) (n + 2)) = M.mass (shell 3 0 n) / 2 / 3 ∧
    M.mass (shell 3 (3 ^ n * c) (n + l)) = M.mass (shell 3 0 n) * (3⁻¹ : ℝ) ^ l := by
  have hb : (3 : R) ∣ 3 ^ n * c := dvd_mul_of_dvd_left (dvd_pow_self _ hn.ne') _
  rw [shell_mass M hp hu hp2 (dvd_zero _) hn,
    (circle_mass M hp hu hp2 hb (by omega : 0 < n + 1)).2,
    (circle_mass M hp hu hp2 hb (by omega : 0 < n + 2)).2,
    shell_mass M hp hu hp2 hb (by omega : 0 < n + l), pow_add, pow_add, pow_add]
  constructor
  · ring
  exact ⟨by ring, by ring, by ring⟩

end BeyondBox.SymmetricCover
