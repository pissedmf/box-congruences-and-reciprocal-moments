module

public import BeyondBox.RankSlack.Cells
public import BeyondBox.TwistParameters.Source
public import BeyondBox.GranvilleCount.Rules

/-!
# Matching the primitive parameter form and the modular test
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RankSlack

open BeyondBox.GranvilleCount BeyondBox.TwistParameters

open Polynomial BeyondBox.GranvilleTwists

variable {f : ℤ[X]} {n m k : ℕ} {positive : Bool}

theorem evaluate_eq (hd : f.natDegree ≤ n) (v : Plane.Pair) :
    Binary.evaluate n f.coeff v = formZ f n v := by
  unfold Binary.evaluate formZ form
  simp only [Int.cast_id]
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ hd)) ?_
  intro i _ hi
  rw [coeff_eq_zero_of_natDegree_lt (by simp only [mem_range] at hi; omega),zero_mul,zero_mul]

lemma class_iff [NeZero (modulus m k)] (v : Plane.Pair) :
    reduce (modulus m k) v ∈ primitiveClasses (modulus m k) (rule .all (formZ f n) m k) ↔
      ((m*k:ℕ):ℤ)^2 ∣ formZ f n v ∧ (content v).Coprime (modulus m k) := by
  rw [primitiveClasses_mem (fun _ _ he => rule_mod .all (form_congr f n _ he))]
  simp [rule,Part.test]

theorem modulus_mem [NeZero (modulus m k)] (hd : f.natDegree ≤ n)
    (v : Binary.Domain n f.coeff positive) :
    reduce (modulus m k) v.val ∈
      primitiveClasses (modulus m k) (rule .all (formZ f n) m k) ↔
      m*k ∣ squarePart (Binary.evaluate n f.coeff v.val) := by
  have hc : content v.val = 1 := v.property.1
  rw [class_iff,← evaluate_eq hd,hc,sq_dvd_iff v.property.2.1]
  simp

end BeyondBox.RankSlack
