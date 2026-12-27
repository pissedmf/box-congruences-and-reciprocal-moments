module

public import BeyondBox.SymmetricCover.Local

/-!
# Normalized cubic models and the tame cases
-/

@[expose] public section

noncomputable section

open BeyondBox.SymmetricCover.Binary
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {R : Type*} [CommRing R] {p c : R} {j k h : ℕ}

/-- Here c is the unit in A / v² = p^k c, and residual is D / v². -/
def normalized (p c : R) (k : ℕ) : Binary R := ⟨1, 0, -(p ^ k * c), -(p ^ k * c)⟩

def residual (p c : R) (k : ℕ) := 4 * p ^ k * c - 27

def reduced (p c : R) (h : ℕ) : Binary R := ⟨1, 0, -(p ^ h * c), -c⟩

theorem cube_power (p : R) (h : ℕ) : p ^ (3 * h) = (p ^ h) ^ 3 := by
  rw [Nat.mul_comm, pow_mul]

theorem disc_reduced (p c : R) (h : ℕ) :
    (reduced p c h).disc = c ^ 2 * residual p c (3 * h) := by
  simp only [reduced, disc, residual, cube_power]
  ring

theorem residual_unit (hp : Prime p) (hp3 : ¬p ∣ (3 : R)) (hk : 0 < k) :
    Level p (residual p c k) 0 := by
  have h₁ : p ∣ 4 * p ^ k * c := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self p hk.ne') _) _
  rw [level_zero, residual, dvd_sub_right h₁]
  intro h₂
  apply hp3
  exact hp.dvd_of_dvd_pow (n := 3) (by norm_num; exact h₂)

variable [IsDomain R] (L : CubicTheory p)

theorem scale_cube (hp : Prime p) (c : R) (h : ℕ) :
    L.exponent (normalized p c (3 * h)) = L.exponent (reduced p c h) := by
  apply L.affine _ _ (p ^ h) 0 (p ^ (3 * h)) (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hp.ne_zero)
  intro x y
  simp only [eval, normalized, reduced, cube_power]
  ring

private theorem direct_model (hp : Prime p) (hc : ¬p ∣ c)
    (hd : Level p (residual p c (3 * h + 1)) j) :
    L.exponent (normalized p c (3 * h + 1)) = 2 + j := by
  let f : Binary R := ⟨1, 0, -(p ^ (h + 1) * c), -(p * c)⟩
  have e : L.exponent (normalized p c (3 * h + 1)) = L.exponent f := by
    apply L.affine _ _ (p ^ h) 0 (p ^ (3 * h)) (pow_ne_zero _ hp.ne_zero)
      (pow_ne_zero _ hp.ne_zero)
    intro x y
    simp only [eval, normalized, f, pow_add, pow_one, cube_power]
    ring
  rw [e]
  have hpc : p ∣ f.c := (dvd_mul_of_dvd_left (dvd_pow_self p
    (by omega : h + 1 ≠ 0)) c).neg_right
  have hd' : Level p f.d 1 := Level.neg ⟨c, hc, by rw [pow_one]⟩
  refine L.maximal _ _ ?_ (Or.inl hp.not_dvd_one)
    (noSquare_eisenstein hp hp.not_dvd_one (dvd_zero p) hpc hd')
  rw [show f.disc = p ^ 2 * (c ^ 2 * residual p c (3 * h + 1)) by
    simp only [disc, f, residual, pow_add, pow_one, cube_power]; ring]
  exact (hd.mul_unit hp (fun e => hc (hp.dvd_of_dvd_pow e))).add_power 2

private theorem reverse_model (hp : Prime p) (hc : ¬p ∣ c)
    (hd : Level p (residual p c (3 * h + 2)) j) :
    L.exponent (normalized p c (3 * h + 2)) = 2 + j := by
  let f : Binary R := ⟨p, 0, -(p ^ (h + 1) * c), -c⟩
  have e : L.exponent (normalized p c (3 * h + 2)) = L.exponent f := by
    apply L.affine _ _ (p ^ (h + 1)) 0 (p ^ (3 * h + 2)) (pow_ne_zero _ hp.ne_zero)
      (pow_ne_zero _ hp.ne_zero)
    intro x y
    simp only [eval, normalized, f, pow_add, pow_one, cube_power]
    ring
  rw [e]
  have hpc : p ∣ f.c := (dvd_mul_of_dvd_left (dvd_pow_self p
    (by omega : h + 1 ≠ 0)) c).neg_right
  have ha : Level p f.a 1 := ⟨1, hp.not_dvd_one, by simp [f]⟩
  have hu : ¬p ∣ f.d := by simpa [f] using hc
  refine L.maximal _ _ ?_ (Or.inr hu)
    (noSquare_reverse hp ha (dvd_zero p) hpc hu)
  rw [show f.disc = p ^ 2 * (c ^ 2 * residual p c (3 * h + 2)) by
    simp only [disc, f, residual, pow_add, pow_one, cube_power]; ring]
  exact (hd.mul_unit hp (fun e => hc (hp.dvd_of_dvd_pow e))).add_power 2

/-- The cases of denominator three in the root valuations, valid even at p=3. -/
theorem noncube_exponent (hp : Prime p) (hc : ¬p ∣ c)
    (hd : Level p (residual p c k) j) (hk : k % 3 ≠ 0) :
    L.exponent (normalized p c k) = 2 + j := by
  obtain ⟨h, rfl | rfl⟩ : ∃ h, k = 3 * h + 1 ∨ k = 3 * h + 2 := ⟨k / 3, by omega⟩
  · exact direct_model L hp hc hd
  · exact reverse_model L hp hc hd

theorem tame_exponent (hp : Prime p) (hp3 : ¬p ∣ (3 : R)) (hc : ¬p ∣ c) (hk : 0 < k) :
    L.exponent (normalized p c k) = if k % 3 = 0 then 0 else 2 := by
  have hd := residual_unit (c := c) hp hp3 hk
  split
  next he =>
    obtain ⟨h, rfl⟩ : ∃ h, k = 3 * h := ⟨k / 3, by omega⟩
    rw [scale_cube L hp]
    apply L.small _ (by decide)
    rw [disc_reduced]
    exact hd.mul_unit hp (fun e => hc (hp.dvd_of_dvd_pow e))
  next he => exact noncube_exponent L hp hc hd he

end BeyondBox.SymmetricCover
