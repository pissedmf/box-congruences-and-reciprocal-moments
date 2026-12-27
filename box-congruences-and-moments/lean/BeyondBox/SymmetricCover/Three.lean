module

public import BeyondBox.SymmetricCover.Tame

/-!
# The cubic discriminant at three, including the exceptional classes
-/

@[expose] public section

noncomputable section

open BeyondBox.SymmetricCover.Binary
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {R : Type*} [CommRing R] {c r : R} {h l : ℕ}

def shift (f : Binary R) (r : R) : Binary R :=
  ⟨f.a, 3 * f.a * r + f.b, f.slope r, f.eval r 1⟩

theorem shift_disc (f : Binary R) (r : R) : (shift f r).disc = f.disc := by
  simp only [shift, disc, eval, Binary.slope]
  ring

/-- When both linear and constant coefficients have the indicated factors,
multiplying the variable by three gives a new integral cubic of index three. -/
def liftThree (a b c d : R) : Binary R := ⟨3 * a, b, c, d⟩

theorem liftThree_disc (a b c d : R) :
    (Binary.mk a b (3 * c) (3 ^ 2 * d)).disc = 3 ^ 2 * (liftThree a b c d).disc := by
  simp only [liftThree, disc]
  ring

variable [IsDomain R] (L : CubicTheory (3 : R))

theorem shift_exponent (f : Binary R) (r : R) :
    L.exponent f = L.exponent (shift f r) := by
  apply L.affine _ _ 1 r 1 one_ne_zero one_ne_zero
  intro x y
  simp only [shift, eval, Binary.slope]
  ring

theorem liftThree_exponent (hp : Prime (3 : R)) (a b c d : R) :
    L.exponent ⟨a, b, 3 * c, 3 ^ 2 * d⟩ = L.exponent (liftThree a b c d) := by
  apply L.affine _ _ 3 0 (3 ^ 2) hp.ne_zero (pow_ne_zero _ hp.ne_zero)
  intro x y
  simp only [eval, liftThree]
  ring

/-- The ordinary and exceptional lifts when the scaled discriminant has order three. -/
theorem wild_three (hp : Prime (3 : R)) (hc : ¬(3 : R) ∣ c)
    (hh : 0 < h) (hd : Level 3 (residual 3 c (3 * h)) 3)
    (hr : r ^ 3 = r) (hrc : (3 : R) ∣ r - c) :
    L.exponent (normalized 3 c (3 * h)) =
      if (3 : R) ^ 2 ∣ r - (1 + 3 ^ h * r) * c then 1 else 3 := by
  let f := shift (reduced 3 c h) r
  have hfd : Level 3 f.disc 3 := by
    rw [show f = shift (reduced 3 c h) r by rfl, shift_disc, disc_reduced]
    exact hd.mul_unit hp (fun e => hc (hp.dvd_of_dvd_pow e))
  have e : f.d = r - (1 + 3 ^ h * r) * c := by
    simp only [f, shift, reduced, eval, hr]
    ring
  have hfb : (3 : R) ∣ f.b := ⟨r, by simp [f, shift, reduced]⟩
  have hfc : (3 : R) ∣ f.c := by
    have he : f.c = 3 * r ^ 2 - 3 ^ h * c := by
      simp only [f, shift, reduced, Binary.slope]; ring
    rw [he]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_pow_self _ hh.ne') _)
  rw [scale_cube L hp, shift_exponent L _ r, ← e]
  change L.exponent f = _
  split
  next he =>
    obtain ⟨q, hq⟩ := hfc
    obtain ⟨u, hu⟩ := he
    have hf : f = ⟨f.a, f.b, 3 * q, 3 ^ 2 * u⟩ := by rw [← hq, ← hu]
    rw [hf, liftThree_exponent L hp]
    rw [hf, liftThree_disc] at hfd
    exact L.small (Level.cancel_power (m := 2) (n := 1) hp hfd) (by decide)
  next he =>
    have h1 : (3 : R) ∣ f.d := by
      rw [e, show r - (1 + 3 ^ h * r) * c = (r - c) - 3 ^ h * (r * c) by ring]
      exact dvd_sub hrc (dvd_mul_of_dvd_left (dvd_pow_self _ hh.ne') _)
    exact L.maximal _ _ hfd (Or.inl hp.not_dvd_one)
      (noSquare_eisenstein hp hp.not_dvd_one hfb hfc ((level_one hp).mpr ⟨h1, he⟩))

def translateOne (c : R) : Binary R := ⟨1, 3, 3 * (1 - c), -(4 * c - 1)⟩

omit [IsDomain R] in
theorem translateOne_eq (c : R) : translateOne c = shift (reduced 3 c 1) 1 := by
  simp only [translateOne, shift, reduced, eval, Binary.slope]
  congr 1 <;> ring

omit [IsDomain R] in
theorem translateOne_level (hp : Prime (3 : R)) (hc : ¬(3 : R) ∣ c)
    (hl : Level 3 (4 * c - 1) l) : Level 3 (translateOne c).disc (3 + l) := by
  rw [translateOne_eq, shift_disc, disc_reduced, show residual 3 c (3 * 1) =
    3 ^ 3 * (4 * c - 1) by unfold residual; ring]
  exact (hl.add_power 3).mul_unit hp (fun e => hc (hp.dvd_of_dvd_pow e))

theorem wild_four (hp : Prime (3 : R)) (hc : ¬(3 : R) ∣ c)
    (hl : Level 3 (4 * c - 1) 1) : L.exponent (normalized 3 c 3) = 4 := by
  rw [show (3 : ℕ) = 3 * 1 by decide, scale_cube L hp, shift_exponent L _ 1, ← translateOne_eq]
  exact L.maximal _ _ (translateOne_level hp hc hl) (Or.inl hp.not_dvd_one)
    (noSquare_eisenstein hp hp.not_dvd_one (dvd_refl _) (dvd_mul_right _ _) hl.neg)

theorem wild_five (hp : Prime (3 : R)) (hc : ¬(3 : R) ∣ c)
    (hl : Level 3 (4 * c - 1) 2) : L.exponent (normalized 3 c 3) = 3 := by
  have hfd := translateOne_level hp hc hl
  have e : (3 : R) ∣ 1 - c := by
    rw [show 1 - c = 3 * c - (4 * c - 1) by ring]
    exact dvd_sub (dvd_mul_right _ _) (hl.dvd (by decide))
  obtain ⟨u, hu, eq⟩ := hl.neg
  have ht : translateOne c = ⟨1, 3, 3 * (1 - c), 3 ^ 2 * u⟩ := by
    unfold translateOne; rw [eq]
  rw [show (3 : ℕ) = 3 * 1 by decide, scale_cube L hp, shift_exponent L _ 1,
    ← translateOne_eq, ht, liftThree_exponent L hp]
  rw [ht, liftThree_disc] at hfd
  have ha : Level 3 (3 * (1 : R)) 1 := ⟨1, hp.not_dvd_one, by simp⟩
  exact L.maximal _ _ (Level.cancel_power (m := 2) (n := 3) hp hfd) (Or.inr hu)
    (noSquare_reverse hp ha (dvd_refl _) e hu)

end BeyondBox.SymmetricCover
