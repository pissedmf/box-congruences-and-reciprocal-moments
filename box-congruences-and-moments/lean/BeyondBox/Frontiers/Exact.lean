module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Divisibility marks versus exact square parts
-/

@[expose] public section

noncomputable section

open Finset ArithmeticFunction
open scoped Classical

namespace BeyondBox.Frontiers


variable {q m d r e : ℕ}

/-- For a squarefree remainder a divisibility mark detects any divisor of the
square part. No coprimality of the square part and the remainder is required. -/
theorem mark_iff (hd : Squarefree d) : r^2 ∣ m^2*d ↔ r ∣ m := by
  constructor
  · intro h
    rcases m.eq_zero_or_pos with rfl | hm
    · exact dvd_zero _
    obtain ⟨g,a,b,hg,hab,rfl,rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right r hm)
    rw [mul_comm a g,mul_comm b g,mul_pow,mul_pow,mul_assoc] at h
    have hv := Nat.dvd_of_mul_dvd_mul_left (pow_pos hg 2) h
    have hs : a^2 ∣ d := (hab.pow 2 2).dvd_of_dvd_mul_left hv
    have ha : a = 1 := Nat.isUnit_iff.mp (hd a (by rwa [← sq]))
    rw [ha,one_mul]
    exact dvd_mul_left _ _
  exact fun h => dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 2) _

theorem exact_unique (hm : m ≠ 0) (hd : Squarefree d) (he : Squarefree e)
    (h : m^2*d = r^2*e) : m = r ∧ d = e := by
  have h₁ : m ∣ r := (mark_iff he).mp (by rw [← h]; exact dvd_mul_right _ _)
  have h₂ : r ∣ m := (mark_iff hd).mp (by rw [h]; exact dvd_mul_right _ _)
  have hh := Nat.dvd_antisymm h₁ h₂
  subst r
  exact ⟨rfl,mul_left_cancel₀ (pow_ne_zero _ hm) h⟩

def squareMarks (q : ℕ) := q.divisors.filter fun r => r^2 ∣ q

theorem mem_squareMarks (hq : q ≠ 0) : r ∈ squareMarks q ↔ r^2 ∣ q := by
  rw [squareMarks,mem_filter,Nat.mem_divisors]
  refine ⟨fun h => h.2,fun hr => ⟨⟨dvd_trans ?_ hr,hq⟩,hr⟩⟩
  rw [sq]
  exact dvd_mul_right _ _

theorem squareMarks_eq (hm : m ≠ 0) (hd : Squarefree d) :
    squareMarks (m^2*d) = m.divisors := by
  ext r
  rw [mem_squareMarks (mul_ne_zero (pow_ne_zero _ hm) hd.ne_zero),mark_iff hd,
    Nat.mem_divisors,and_iff_left hm]

theorem squarefree_iff_unit (hd : Squarefree d) : Squarefree (m^2*d) ↔ m = 1 := by
  constructor
  · intro hs
    exact Nat.isUnit_iff.mp (hs m (by rw [← sq]; exact dvd_mul_right _ _))
  rintro rfl
  simpa using hd

/-- Finite inversion detects exactness. Analytic tail control is a separate question. -/
theorem exact_indicator (hq : q ≠ 0) :
    ∑ r ∈ squareMarks q, moebius r = if Squarefree q then (1:ℤ) else 0 := by
  obtain ⟨m,d,rfl,hd⟩ := exists_sq_mul_squarefree q
  have hm : m ≠ 0 := fun h => hq (by simp [h])
  rw [squareMarks_eq hm hd,← coe_mul_zeta_apply,moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]
  simp only [squarefree_iff_unit hd]

/-- The inversion weights are placed on the additional squared multiples of a
candidate square part, giving one exactly for its squarefree cofactor. -/
theorem exact_marks (hq : q ≠ 0) (hm : m^2 ∣ q) :
    (∑ r ∈ q.divisors.filter (fun r => (m*r)^2 ∣ q), moebius r) =
      if Squarefree (q/m^2) then (1:ℤ) else 0 := by
  have hp : 0 < m^2 := Nat.pos_of_dvd_of_pos hm (Nat.pos_of_ne_zero hq)
  have hd : q/m^2 ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd
    (Nat.pos_of_ne_zero hq) hm) hp)
  rw [← exact_indicator hd]
  congr 1
  ext r
  rw [mem_squareMarks hd,Nat.dvd_div_iff_mul_dvd hm,mem_filter,mul_pow]
  refine ⟨fun h => h.2,fun h => ⟨Nat.mem_divisors.mpr ⟨dvd_trans ?_ h,hq⟩,h⟩⟩
  rw [sq r]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

end BeyondBox.Frontiers
