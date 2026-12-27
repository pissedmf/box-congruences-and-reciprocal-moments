module

public import BeyondBox.GranvilleCount.Regions
public import BeyondBox.GranvilleCount.Davenport
public import BeyondBox.GranvilleCount.Match

/-!
# Local densities of both discriminant parts
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.GranvilleCount

theorem modulus_nonzero {m k : ℕ} (h : m*k ≠ 0) : NeZero (modulus m k) :=
  ⟨mul_ne_zero (by norm_num) (pow_ne_zero _ h)⟩

theorem modulus_dvd (m k : ℕ) : m*k ∣ modulus m k :=
  dvd_mul_of_dvd_right (dvd_pow_self _ (by norm_num : 2 ≠ 0)) _

def lineDensity (a : Part) (f : ℤ[X]) (m k : ℕ) : ℝ :=
  if h : m*k = 0 then 0 else
    let _ := modulus_nonzero h
    lineMass (modulus m k) (rule a (fun x ↦ f.eval x) m k)

def planeDensity (a : Part) (f : ℤ[X]) (n m k : ℕ) : ℝ :=
  if h : m*k = 0 then 0 else
    let _ := modulus_nonzero h
    planeMass (modulus m k) (rule a (formZ f n) m k)

variable {f : ℤ[X]} {n m k : ℕ} {A : ℕ → ℕ → ℝ}

theorem lineDensity_eq (h : m*k ≠ 0) (a : Part) :
    let _ := modulus_nonzero h
    lineDensity a f m k = lineMass (modulus m k) (rule a (fun x ↦ f.eval x) m k) :=
  dite_eq_right h

theorem planeDensity_eq (h : m*k ≠ 0) (a : Part) :
    let _ := modulus_nonzero h
    planeDensity a f n m k = planeMass (modulus m k) (rule a (formZ f n) m k) :=
  dite_eq_right h

theorem lineDensity_restrict (a : Part) (h : Density (lineDensity .all f)) :
    Density (lineDensity a f) := by
  refine h.dominate (fun m k ↦ ?_) (fun m k ↦ ?_)
  · unfold lineDensity
    split
    · exact le_rfl
    · unfold lineMass
      positivity
  · by_cases he : m*k = 0
    · simp [lineDensity, he]
    let _ := modulus_nonzero he
    rw [lineDensity_eq he, lineDensity_eq he, lineMass, lineMass]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)
    exact classSet_mono _ fun x hx ↦ ⟨trivial,hx.2⟩

theorem planeDensity_restrict (a : Part) (h : Density (planeDensity .all f n)) :
    Density (planeDensity a f n) := by
  refine h.dominate (fun m k ↦ ?_) (fun m k ↦ ?_)
  · unfold planeDensity
    split
    · exact le_rfl
    · unfold planeMass
      exact mul_nonneg (by positivity) (primitiveMass_pos _).le
  · by_cases he : m*k = 0
    · simp [planeDensity, he]
    let _ := modulus_nonzero he
    rw [planeDensity_eq he, planeDensity_eq he, planeMass, planeMass]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card ?_)) (sq_nonneg _)) (primitiveMass_pos _).le
    exact classSet_mono _ fun x hx ↦ ⟨⟨trivial,hx.1.2⟩,hx.2⟩

/-- CRT identity at the finite modulus alone, before the primitive sieve. -/
def LineLocal (f : ℤ[X]) (A : ℕ → ℕ → ℝ) : Prop :=
  ∀ m k, ∀ h : m*k ≠ 0,
    let _ := modulus_nonzero h
    lineMass (modulus m k) (rule .all (fun x ↦ f.eval x) m k) =
      ∏ p ∈ (modulus m k).primeFactors, A p ((m*k).factorization p)

def PlaneLocal (f : ℤ[X]) (n : ℕ) (A : ℕ → ℕ → ℝ) : Prop :=
  ∀ m k, ∀ h : m*k ≠ 0,
    let _ := modulus_nonzero h
    ((primitiveClasses (modulus m k) (rule .all (formZ f n) m k)).card : ℝ) /
      (modulus m k:ℝ)^2 = ∏ p ∈ (modulus m k).primeFactors, A p ((m*k).factorization p)

theorem LineLocal.eq (h : LineLocal f A) (ha : LocalLaw A)
    (hb : ∀ p : ℕ, p.Prime → A p 0 = 1) :
    lineDensity .all f = law A 1 := by
  funext m k
  by_cases he : m*k = 0
  · simp [lineDensity, law, he]
  rw [lineDensity_eq he, h m k he, law, one_mul]
  exact line_match ha hb he (modulus_nonzero he).out (modulus_dvd m k)

theorem PlaneLocal.eq (h : PlaneLocal f n A) (ha : LocalLaw A)
    (hb : ∀ p : ℕ, p.Prime → A p 0 = 1 - 1/(p:ℝ)^2) :
    planeDensity .all f n = law A (primitiveMass 1) := by
  funext m k
  by_cases he : m*k = 0
  · simp [planeDensity, law, he]
  rw [planeDensity_eq he, planeMass, h m k he]
  exact plane_match ha hb he (modulus_nonzero he).out (modulus_dvd m k)

end BeyondBox.GranvilleCount
