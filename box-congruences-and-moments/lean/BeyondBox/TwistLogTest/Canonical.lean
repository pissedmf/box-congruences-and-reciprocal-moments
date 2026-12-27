module

public import BeyondBox.TwistLogTest.Data
public import BeyondBox.TwistKummer.Canonical
public import Mathlib.Data.Rat.Lemmas

/-!
# The canonical height of the split twists
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace BeyondBox.TwistLogTest


lemma positive_naive {a b : ℕ} (hb : 0 < b) (hle : b ≤ a) (hc : a.Coprime b) :
    TwistKummer.naive (a / (b:ℚ)) = a := by
  have hb' : (0:ℤ) < b := by exact_mod_cast hb
  have hc' : (a:ℤ).natAbs.Coprime (b:ℤ).natAbs := by simpa using hc
  have hn := Rat.num_div_eq_of_coprime hb' hc'
  have hd := Rat.den_div_eq_of_coprime hb' hc'
  simp only [Int.cast_natCast] at hn hd
  have hd' : (a/(b:ℚ)).den = b := by exact_mod_cast hd
  rw [TwistKummer.naive,hn,hd',Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  exact max_eq_left (Nat.cast_le.mpr hle)

theorem split_nonsingular : 4*(-1:ℤ)^3 + 27*(0:ℤ)^2 ≠ 0 := by norm_num

/-- The height of a point on d t² = x³ - x, normalized by the projective
duplication limit on the common x-line of the twists. -/
def splitHeight : Height := fun d x t => TwistKummer.Duplication.canonical (-1) 0 d x t

theorem splitHeight_limit (d : ℕ) (x t : ℚ) :
    Tendsto (fun n : ℕ => ((1:ℝ)/4)^n * TwistKummer.Duplication.sequence (-1) 0 x n)
      atTop (𝓝 (2 * splitHeight d x t)) :=
  TwistKummer.Duplication.canonical_limit split_nonsingular d x t

theorem splitHeight_comparison : ∃ K, LeBoudecHeight splitHeight K := by
  obtain ⟨C,hC,hu⟩ := TwistKummer.Duplication.uniform split_nonsingular
  refine ⟨C/6, ?_⟩
  intro d _ a b hb hle hc t _
  have he := TwistKummer.Duplication.estimate hC (hu (a / (b:ℚ)))
    (splitHeight_limit d _ t)
  rw [TwistKummer.Duplication.sequence_zero,positive_naive hb hle hc] at he
  exact abs_le.mpr ⟨by linarith [(abs_le.mp he).1],by linarith [(abs_le.mp he).2]⟩

/-- The count in the split-cubic test, including its moving threshold. -/
def splitCount (α X : ℝ) := count splitHeight α X

theorem mem_split {d : ℕ} {α X : ℝ} :
    d ∈ twists splitHeight α X ↔
      0 < d ∧ (d:ℝ) ≤ X ∧ Squarefree d ∧
      ∃ x t : ℚ, d*t^2 = x^3-x ∧ 0 < splitHeight d x t ∧
        splitHeight d x t ≤ (1/8+α)*Real.log d := by
  rw [twists,Finset.mem_filter,Finset.mem_Icc,eligible]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨h1,(Nat.le_floor_iff' (Nat.ne_of_gt h1)).mp h2,h3⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨⟨h1,Nat.le_floor h2⟩,h3⟩

end BeyondBox.TwistLogTest
