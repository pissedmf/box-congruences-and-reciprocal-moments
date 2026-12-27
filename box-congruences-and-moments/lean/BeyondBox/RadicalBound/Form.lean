module

public import BeyondBox.RadicalBound.Coordinates
public import BeyondBox.RadicalBound.Bundle
public import BeyondBox.RadicalBound.Heights
public import Mathlib.Tactic.FinCases

/-!
# Primitive representatives, projective frames and prime contacts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open Real Height BoxMoments.Birational BoxMoments.LocalHeights

/-- Mathlib's absolute rational height agrees with the prescribed height.
If the denominator is zero the primitive numerator is a unit and both
sides are zero. -/
theorem Pair.logHeight_slope (x : Pair) (hx : IsCoprime x.a x.b) :
    logHeight₁ x.slope = log x.height := by
  let v : Fin 2 → ℤ := ![x.a, x.b]
  have hg : univ.gcd v = 1 := by
    have ha : univ.gcd v ∣ x.a := gcd_dvd (mem_univ 0)
    have hb : univ.gcd v ∣ x.b := gcd_dvd (mem_univ 1)
    rw [← Finset.normalize_gcd, normalize_eq_one]
    obtain ⟨c, d, h⟩ := hx
    apply isUnit_of_dvd_one
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)
  have hv : ![(x.a : ℚ), (x.b : ℚ)] = ((↑) : ℤ → ℚ) ∘ v := by
    funext i
    fin_cases i <;> simp [v]
  have hm : (⨆ i, |v i|) = max |x.a| |x.b| := by
    apply le_antisymm
    · apply ciSup_le
      intro i
      fin_cases i <;> simp [v]
    exact max_le (Finite.le_ciSup (fun i => |v i|) 0) (Finite.le_ciSup (fun i => |v i|) 1)
  rw [slope, logHeight₁_div_eq_logHeight, hv, Rat.logHeight_eq_max_abs_of_gcd_eq_one hg, hm]
  simp [height]

variable {A Ω I : Type*} {height : A → ℝ} {F : A → ℕ} {n : ℕ}

/-- One form and its primitive representatives fix the entire arithmetic
input, including the treatment of either sign and the point at infinity. -/
structure Form (height : A → ℝ) (F : A → ℕ) (n : ℕ) where
  rep : A → Pair
  injective : Function.Injective rep
  primitive : ∀ x, IsCoprime (rep x).a (rep x).b
  measured : ∀ x, (rep x).height = height x
  coeff : Fin (n + 1) → ℤ
  value : ∀ x, (Pair.value coeff (rep x)).natAbs = F x
  pos : ∀ x, 0 < F x

namespace Form

variable (u : Form height F n)

def growth : Growth height F n := by
  have h := Pair.growth u.rep u.coeff u.primitive (fun x =>
    Int.natAbs_pos.mp (show 0 < (Pair.value u.coeff (u.rep x)).natAbs by rw [u.value]; exact u.pos x))
  simpa only [u.measured, u.value] using h

def coord (x : A) := (u.rep x).slope

theorem logHeight (x : A) : logHeight₁ (u.coord x) = log (height x) := by
  rw [coord, Pair.logHeight_slope _ (u.primitive x), u.measured]

/-- A root of the homogeneous form modulo `p`. -/
def reduces (p : ℕ) (x : A) : Prop :=
  (∑ i, (u.coeff i : ZMod p) *
    (((u.rep x).a : ZMod p) ^ (i : ℕ) * ((u.rep x).b : ZMod p) ^ (n - (i : ℕ)))) = 0

theorem contact {p : ℕ} (hp : p.Prime) {x : A} (h : u.reduces p x) :
    p ∈ (F x).primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, (u.pos x).ne'⟩
  rw [← u.value]
  have h₀ : (p : ℤ) ∣ Pair.value u.coeff (u.rep x) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [reduces, Pair.value, Int.cast_sum, Int.cast_mul, Int.cast_pow] using h
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h₀

end Form

/-- A hyperplane pullback in the height machine, with the standard
absolute height in the chosen coordinates. -/
structure Hyperplane (T : Theory Ω I) (u : Form height F n) (x : Ω → A) where
  divisor : I → ℤ
  represents : T.represents divisor (fun z => primitive (logHeight₁ (u.coord (x z))))

def Hyperplane.bundle {T : Theory Ω I} {u : Form height F n} {x : Ω → A}
    (H : Hyperplane T u x) : Bundle T (fun z => log (height (x z))) where
  divisor := H.divisor
  metric := fun z => primitive (logHeight₁ (u.coord (x z)))
  represents := H.represents
  reads _ := (total_primitive _).trans (u.logHeight _)

end BeyondBox.RadicalBound
