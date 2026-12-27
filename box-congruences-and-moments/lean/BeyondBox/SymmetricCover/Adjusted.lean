module

public import BeyondBox.SymmetricCover.Good
public import BeyondBox.SymmetricCover.CertPlus
public import BeyondBox.SymmetricCover.CertMinus

/-!
# From the polynomial certificates to the adjusted local Euler factors
-/

@[expose] public section

noncomputable section

open Set BeyondBox.SymmetricCover.Piece
open scoped Classical

namespace BeyondBox.SymmetricCover

def signValue (neg : Bool) : ℝ := if neg then -1 else 1

def pieceProduct : List Piece → ℝ → ℝ
  | [], _ => 1
  | t :: ts, x => (1 - t.argument x) ^ t.w * pieceProduct ts x

def adjusted (neg : Bool) (x : ℝ) :=
  good (signValue neg) x * pieceProduct (piecesFor neg acceleration) x

def numerator (neg : Bool) := if neg then numMinus else numPlus
def remainderPoly (neg : Bool) := if neg then remMinus else remPlus

theorem full_certificate (neg : Bool) :
    LogCertificate (numerator neg) (remainderPoly neg) (pieces neg) := by
  cases neg
  · exact certPlus
  · exact certMinus

theorem pieceProduct_log {ts : List Piece} {x : ℝ}
    (ht : ∀ t ∈ ts, 0 < t.j) (hx : x ∈ Icc (0 : ℝ) (1 / 5)) :
    0 < pieceProduct ts x ∧ Real.log (pieceProduct ts x) = total logTerm ts x := by
  induction ts with
  | nil => simp [pieceProduct, total]
  | cons t ts ih =>
    obtain ⟨hp, he⟩ := ih (fun a ha => ht a (List.mem_cons_of_mem _ ha))
    have h : 0 < 1 - t.argument x := by
      linarith [denominator_bound (ht t List.mem_cons_self) hx]
    have hz := zpow_pos h t.w
    rw [pieceProduct]
    refine ⟨mul_pos hz hp, ?_⟩
    rw [Real.log_mul hz.ne' hp.ne', Real.log_zpow, he, total, logTerm]

theorem numerator_eq (neg : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 5)) :
    1 + (numerator neg).value x =
      good (signValue neg) x * (1 - x ^ 8) * (1 - x ^ 9) := by
  have h : x < 1 := hx.2.trans_lt (by norm_num)
  have h₇ := (sub_pos.mpr (pow_lt_one₀ hx.1 h (by decide : (7 : ℕ) ≠ 0))).ne'
  have h₈ := (sub_pos.mpr (pow_lt_one₀ hx.1 h (by decide : (8 : ℕ) ≠ 0))).ne'
  have h₉ := (sub_pos.mpr (pow_lt_one₀ hx.1 h (by decide : (9 : ℕ) ≠ 0))).ne'
  cases neg <;>
    norm_num [signValue, good, uTwo, uThree, blockThree, numerator, numPlus, numMinus,
      Sparse.value] <;> field_simp <;> ring

theorem adjusted_eq (neg : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 5)) :
    adjusted neg x = (1 + (numerator neg).value x) * pieceProduct (pieces neg) x := by
  have h : x < 1 := hx.2.trans_lt (by norm_num)
  have h₈ := (sub_pos.mpr (pow_lt_one₀ hx.1 h (by decide : (8 : ℕ) ≠ 0))).ne'
  have h₉ := (sub_pos.mpr (pow_lt_one₀ hx.1 h (by decide : (9 : ℕ) ≠ 0))).ne'
  rw [adjusted, numerator_eq neg hx, pieces, pieceProduct, pieceProduct]
  simp only [argument, Piece.sign, Bool.false_eq_true, ↓reduceIte, one_mul, zpow_neg_one]
  field_simp

theorem adjusted_bound (neg : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 5)) :
    0 < adjusted neg x ∧ |Real.log (adjusted neg x)| ≤ 100000000 * x ^ 50 := by
  have cert := full_certificate neg
  have hp : 0 < 1 + (numerator neg).value x := by
    linarith [Sparse.positive cert.degrees cert.small hx]
  obtain ⟨h, he⟩ := pieceProduct_log cert.positive hx
  rw [adjusted_eq neg hx]
  refine ⟨mul_pos hp h, ?_⟩
  rw [Real.log_mul hp.ne' h.ne', he]
  exact cert.log_bound hx

end BeyondBox.SymmetricCover
