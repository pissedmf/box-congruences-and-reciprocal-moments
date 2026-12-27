module

public import BeyondBox.GranvilleCount.Coprime

/-!
# Exact primitive-vector sieve in residue classes
-/

@[expose] public section

noncomputable section

open Finset ArithmeticFunction
open scoped Classical

namespace BeyondBox.GranvilleCount

open scoped ArithmeticFunction.Moebius

/-- The same coprimality restriction as in the off-modulus density. -/
def sieveSign (q l : ℕ) : ℝ := if l.Coprime q then (μ l:ℝ) else 0

variable {q : ℕ} {P : ℝ}

theorem sieveSign_exact {g : ℕ} (hg : 0 < g) (hgP : (g:ℝ) ≤ P) (hcop : g.Coprime q) :
    (∑ l ∈ below P, if l ∣ g then sieveSign q l else 0) = if g = 1 then 1 else 0 := by
  have he : (below P).filter (fun l ↦ l ∣ g) = g.divisors := by
    ext l
    rw [mem_filter, Nat.mem_divisors]
    refine ⟨fun h ↦ ⟨h.2, hg.ne'⟩, fun h ↦ ⟨?_, h.1⟩⟩
    exact mem_below.mpr ⟨Nat.pos_of_dvd_of_pos h.1 hg,
      (Nat.cast_le.mpr (Nat.le_of_dvd hg h.1)).trans hgP⟩
  rw [← sum_filter, he, ← sum_mu]
  exact sum_congr rfl (fun l hl ↦ ite_eq_left
    (hcop.of_dvd_left (Nat.mem_divisors.mp hl).1))

variable {X R : Type*}

/-- The points have passed the divisibility and local primitivity tests at the modulus.
`g` records the gcd of the two coordinates and `c` records the residue class. -/
structure Classes (s : Finset X) (g : X → ℕ) (c : X → R)
    (res : Finset R) (q : ℕ) (P : ℝ) : Prop where
  cover : ∀ x ∈ s, c x ∈ res
  positive : ∀ x ∈ s, 0 < g x
  bounded : ∀ x ∈ s, (g x : ℝ) ≤ P
  coprime : ∀ x ∈ s, (g x).Coprime q
  card : (res.card : ℝ) ≤ (q:ℝ)^2

def classCount (s : Finset X) (g : X → ℕ) (c : X → R) (r : R) (l : ℕ) : ℝ :=
  (s.filter fun x ↦ c x = r ∧ l ∣ g x).card

def primitiveCount (s : Finset X) (g : X → ℕ) : ℝ :=
  (s.filter fun x ↦ g x = 1).card

variable {s : Finset X} {g : X → ℕ} {c : X → R} {res : Finset R}

theorem Classes.sum_class (h : Classes s g c res q P) (l : ℕ) :
    (∑ r ∈ res, classCount s g c r l) = ∑ x ∈ s, if l ∣ g x then (1:ℝ) else 0 := by
  simp only [classCount, ← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  by_cases hd : l ∣ g x
  · simp only [hd, and_true, ite_true, sum_ite_eq, ite_eq_left (h.cover _ hx)]
  · simp [hd]

theorem Classes.identity (h : Classes s g c res q P) :
    primitiveCount s g =
      ∑ r ∈ res, ∑ l ∈ below P, sieveSign q l * classCount s g c r l := by
  rw [sum_comm]
  simp_rw [← Finset.mul_sum, h.sum_class, Finset.mul_sum]
  rw [sum_comm]
  unfold primitiveCount
  rw [← sum_boole]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [← sieveSign_exact (h.positive x hx) (h.bounded x hx) (h.coprime x hx)]
  exact sum_congr rfl (fun l _ ↦ by split <;> simp)

/-- One unsigned lattice estimate, followed by all the gcd weights. -/
theorem progression_sum {W C : ℝ} {f : ℕ → ℝ} (hP : 1 ≤ P) (hC : 0 ≤ C)
    (h : ∀ l ∈ below P, l.Coprime q →
      |f l - W / (l:ℝ)^2| ≤ C * (1 + P * (l:ℝ)⁻¹)) :
    |(∑ l ∈ below P, sieveSign q l * f l) -
       W * ∑ l ∈ below P, sieveTerm q l| ≤ C * P * (2 + Real.log P) := by
  have hp := zero_le_one.trans hP
  rw [Finset.mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ l ∈ below P, C * (1 + P * (l:ℝ)⁻¹)) ?_ ?_
  · apply sum_le_sum
    intro l hl
    by_cases hc : l.Coprime q
    · rw [sieveSign, sieveTerm, ite_eq_left hc, ite_eq_left hc,
        show (μ l:ℝ) * f l - W * ((μ l:ℝ) / (l:ℝ)^2) =
          (μ l:ℝ) * (f l - W/(l:ℝ)^2) by ring, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_mu l)).trans (h l hl hc)
    · simp only [sieveSign, sieveTerm, hc, ite_false, zero_mul, mul_zero, sub_zero, abs_zero]
      positivity
  · rw [← Finset.mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (add_le_add (below_card hp)
      (mul_le_mul_of_nonneg_left (harmonic_bound hP) hp)) hC).trans_eq ?_
    ring

/-- The boundary discrepancy grows by a logarithm after imposing all primitive
conditions. Extending the main sum to infinity costs at most `8 P` in total. -/
theorem Classes.bound {V C : ℝ} (h : Classes s g c res q P)
    (hP : 1 ≤ P) (hC : 0 ≤ C) (hV : 0 ≤ V) (hV' : V ≤ 4 * P^2)
    (hlattice : ∀ r ∈ res, ∀ l ∈ below P, l.Coprime q →
      |classCount s g c r l - (V/(q:ℝ)^2) / (l:ℝ)^2| ≤ C * (1 + P * (l:ℝ)⁻¹)) :
    |primitiveCount s g - V * (res.card / (q:ℝ)^2 * primitiveMass q)| ≤
       (q:ℝ)^2 * (C * P * (2 + Real.log P)) + 8 * P := by
  have hp := zero_lt_one.trans_le hP
  have hlog := Real.log_nonneg hP
  let z := ∑ l ∈ below P, sieveTerm q l
  let W := V / (q:ℝ)^2
  refine (abs_sub_le _ ((res.card:ℝ) * (W * z)) _).trans (add_le_add ?_ ?_)
  · rw [h.identity, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _
      (fun r hr ↦ progression_sum hP hC (hlattice r hr))).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h.card (by positivity)
  · rw [show (res.card:ℝ) * (W * z) - V * (res.card / (q:ℝ)^2 * primitiveMass q) =
        (V * (res.card / (q:ℝ)^2)) * (z - primitiveMass q) by unfold W; ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ V * (res.card / (q:ℝ)^2)), abs_sub_comm]
    have hc : (res.card:ℝ) / (q:ℝ)^2 ≤ 1 := div_le_one_of_le₀ h.card (by positivity)
    refine (mul_le_mul ((mul_le_of_le_one_right hV hc).trans hV')
      (sieve_remainder q hP) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    ring

end BeyondBox.GranvilleCount
