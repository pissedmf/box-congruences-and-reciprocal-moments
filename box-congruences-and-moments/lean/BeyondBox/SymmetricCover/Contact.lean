module

public import BeyondBox.SymmetricCover.Tame

/-!
# Quadratic contact and the prime 31
-/

@[expose] public section

noncomputable section

open BeyondBox.SymmetricCover.Binary
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {R : Type*} [CommRing R] {p a u v c : R} {k j : ℕ}

def specialized (a v : R) : Binary R := ⟨1, 0, -a, -(v * a)⟩
def resolvent (a v : R) := 4 * a - 27 * v ^ 2

theorem local_discriminant (a v : R) :
    (specialized a v).disc = a ^ 2 * resolvent a v := by
  simp only [specialized, disc, resolvent]
  ring

theorem res_eq (u v : R) : resolvent (u ^ 2 - v ^ 2) v = 4 * u ^ 2 - 31 * v ^ 2 := by
  unfold resolvent
  ring

theorem normalize_branch [IsDomain R] (L : CubicTheory p) (hv : v ≠ 0)
    (ha : a = p ^ k * c * v ^ 2) :
    L.exponent (specialized a v) = L.exponent (normalized p c k) := by
  apply L.affine _ _ v 0 (v ^ 3) hv (pow_ne_zero _ hv)
  intro x y
  simp only [eval, specialized, normalized, ha]
  ring

theorem normalize_resolvent (ha : a = p ^ k * c * v ^ 2) :
    resolvent a v = v ^ 2 * residual p c k := by
  unfold resolvent residual
  rw [ha]
  ring

theorem separated (hp : Prime p) (hp3 : ¬p ∣ (3 : R))
    (hprim : ¬p ∣ u ∨ ¬p ∣ v) (ha : p ∣ u ^ 2 - v ^ 2) :
    ¬p ∣ resolvent (u ^ 2 - v ^ 2) v := by
  have hv : ¬p ∣ v := by
    intro hv
    have hu := (dvd_sub_left (dvd_trans hv (dvd_pow_self v (by decide : (2 : ℕ) ≠ 0)))).mp ha
    exact hprim.elim (fun e => e (hp.dvd_of_dvd_pow hu)) (fun e => e hv)
  rw [resolvent, dvd_sub_right (dvd_mul_of_dvd_right ha _)]
  intro e
  rcases hp.dvd_or_dvd e with h | h
  · exact hp3 (hp.dvd_of_dvd_pow (n := 3) (by norm_num; exact h))
  · exact hv (hp.dvd_of_dvd_pow h)

theorem simple_contact (hp : Prime p) (hp3 : ¬p ∣ (3 : R)) (ha : ¬p ∣ a)
    (hd : p ∣ resolvent a v) :
    p ∣ (specialized a v).eval (3 * v) 1 ∧ ¬p ∣ (specialized a v).slope (3 * v) := by
  constructor
  · rw [show (specialized a v).eval (3 * v) 1 = -(v * resolvent a v) by
      simp only [specialized, eval, resolvent]; ring]
    exact (dvd_mul_of_dvd_right hd _).neg_right
  · rw [show (specialized a v).slope (3 * v) = 3 * a - resolvent a v by
      simp only [specialized, Binary.slope, resolvent]; ring, dvd_sub_left hd]
    exact fun e => (hp.dvd_or_dvd e).elim hp3 ha

theorem unit_exponent (L : CubicTheory p) (hp : Prime p) (hp2 : ¬p ∣ (2 : R))
    (hp3 : ¬p ∣ (3 : R)) (ha : ¬p ∣ a) (hd : Level p (resolvent a v) j) :
    L.exponent (specialized a v) = j % 2 := by
  have h : Level p (specialized a v).disc j := by
    rw [local_discriminant]
    exact hd.mul_unit hp (fun e => ha (hp.dvd_of_dvd_pow e))
  by_cases e : j = 0
  · subst j
    exact L.small h (by decide)
  obtain ⟨h₁, h₂⟩ := simple_contact hp hp3 ha (hd.dvd (Nat.pos_of_ne_zero e))
  exact L.simple hp2 _ _ _ h h₁ h₂

theorem at_thirty_one (hp : Prime (31 : R)) (hprim : ¬(31 : R) ∣ u ∨ ¬(31 : R) ∣ v)
    (hd : (31 : R) ∣ resolvent (u ^ 2 - v ^ 2) v) :
    Level 31 (resolvent (u ^ 2 - v ^ 2) v) 1 := by
  rw [res_eq] at hd ⊢
  have h4 : ¬(31 : R) ∣ 4 := by
    intro e
    exact hp.not_dvd_one (by
      rw [show (1 : R) = 8 * 4 - 31 by ring]
      exact dvd_sub (dvd_mul_of_dvd_right e _) (dvd_refl _))
  have h := (dvd_sub_left (dvd_mul_right (31 : R) (v ^ 2))).mp hd
  have hu := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd h).resolve_left h4)
  have hv := hprim.resolve_left (not_not.mpr hu)
  obtain ⟨w, rfl⟩ := hu
  refine ⟨4 * 31 * w ^ 2 - v ^ 2, ?_, by ring⟩
  rw [dvd_sub_right (dvd_mul_of_dvd_left (dvd_mul_left (31 : R) 4) _)]
  exact fun e => hv (hp.dvd_of_dvd_pow e)

end BeyondBox.SymmetricCover
