module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod

/-!
# Positive integer intervals and the visible-point count
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProjectedBoxes

/-- An interval of standard positive representatives with left endpoint excluded. -/
structure Band where
  lo : ℕ
  len : ℕ

namespace Band

def top (I : Band) := I.lo + I.len
def pts (I : Band) := Ioc I.lo I.top
def quot (I : Band) (d : ℕ) : Band := ⟨I.lo / d, I.top / d - I.lo / d⟩

@[simp] theorem card_pts (I : Band) : I.pts.card = I.len := by
  simp [pts, top]

theorem le_top (I : Band) : I.len ≤ I.top := Nat.le_add_left _ _

theorem quot_top (I : Band) (d : ℕ) : (I.quot d).top = I.top / d :=
  Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right _ _))

theorem mem {I : Band} {n : ℕ} : n ∈ I.pts ↔ I.lo < n ∧ n ≤ I.top := mem_Ioc

theorem mem_quot {I : Band} {d u : ℕ} (hd : 0 < d) :
    u ∈ (I.quot d).pts ↔ d * u ∈ I.pts := by
  rw [mem, quot_top, mem, Nat.le_div_iff_mul_le hd, mul_comm u]
  change (I.lo / d < u ∧ _) ↔ _
  rw [Nat.div_lt_iff_lt_mul hd, mul_comm u]

theorem quot_len (I : Band) {d : ℕ} (hd : 0 < d) :
    |((I.quot d).len : ℝ) - (I.len : ℝ) / d| ≤ 1 := by
  have h : 0 < (d : ℝ) := by exact_mod_cast hd
  have h₁ := Nat.mod_lt I.top hd
  have h₂ := Nat.mod_lt I.lo hd
  have e : ((I.quot d).len : ℝ) * d + ((I.top % d : ℕ) : ℝ) = (I.len : ℝ) + ((I.lo % d : ℕ) : ℝ) := by
    norm_cast
    have ht : (I.quot d).len + I.lo / d = I.top / d := by
      rw [add_comm]
      exact I.quot_top d
    have hs := congrArg (· * d) ht
    rw [add_mul] at hs
    have ha := Nat.mod_add_div I.top d
    have hb := Nat.mod_add_div I.lo d
    rw [mul_comm d] at ha hb
    unfold top at *
    omega
  have h₁' : ((I.top % d : ℕ) : ℝ) < d := by exact_mod_cast h₁
  have h₂' : ((I.lo % d : ℕ) : ℝ) < d := by exact_mod_cast h₂
  have h₃ : (0 : ℝ) ≤ (I.top % d : ℕ) := by positivity
  have h₄ : (0 : ℝ) ≤ (I.lo % d : ℕ) := by positivity
  apply (mul_le_mul_iff_left₀ h).mp
  rw [show |((I.quot d).len : ℝ) - (I.len : ℝ) / d| * d =
      |(((I.quot d).len : ℝ) - (I.len : ℝ) / d) * d| by rw [abs_mul, abs_of_pos h],
    sub_mul, div_mul_cancel₀ _ h.ne', one_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Band

variable {q : ℕ}

/-- The modular hyperbola before imposing visibility. -/
def hits (a : ZMod q) (I J : Band) :=
  (I.pts ×ˢ J.pts).filter fun z => (z.1 : ZMod q) * z.2 = a

/-- The count in the synthesis. -/
def visible (a : ZMod q) (I J : Band) :=
  ((hits a I J).filter fun z => Nat.Coprime z.1 z.2).card

/-- The auxiliary count after division by a common divisor. -/
def row (a : ZMod q) (I J : Band) (d : ℕ) :=
  ((I.quot d).pts ×ˢ (J.quot d).pts).filter fun z =>
    (d : ZMod q)^2 * z.1 * z.2 = a

def mass (a : ZMod q) (I J : Band) (d : ℕ) : ℝ := (row a I J d).card

theorem mass_nn (a : ZMod q) (I J : Band) (d : ℕ) : 0 ≤ mass a I J d :=
  Nat.cast_nonneg _

theorem mem_row {a : ZMod q} {I J : Band} {d : ℕ} {z : ℕ × ℕ} :
    z ∈ row a I J d ↔ (z.1 ∈ (I.quot d).pts ∧ z.2 ∈ (J.quot d).pts) ∧
      (d : ZMod q)^2 * z.1 * z.2 = a := by
  simp only [row, mem_filter, mem_product]

theorem row_empty {a : ZMod q} (ha : IsUnit a) (I J : Band) {d : ℕ}
    (hd : ¬ Nat.Coprime d q) : row a I J d = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z hz
  apply hd
  rw [← ZMod.isUnit_iff_coprime]
  apply isUnit_of_dvd_unit _ ha
  rw [← (mem_row.mp hz).2, pow_two]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

end BeyondBox.ProjectedBoxes
