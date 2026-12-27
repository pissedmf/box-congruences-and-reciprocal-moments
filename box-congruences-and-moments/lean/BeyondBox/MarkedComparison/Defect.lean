module

public import BeyondBox.MarkedComparison.Delete
public import BeyondBox.MarkedComparison.EulerFactors
public import BeyondBox.MarkedComparison.Moment
public import BeyondBox.MarkedComparison.Atlas

/-!
# Removing the repeated-prime defect from a marked law
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

def multiple (X d : ℕ) := (Icc 1 X).filter (d ∣ ·)

theorem multiple_card (X : ℕ) {d : ℕ} (hd : 0 < d) :
    ((multiple X d).card : ℝ) ≤ (X : ℝ) / d := by
  have h : (multiple X d).card ≤ (Icc 1 (X/d)).card := by
    apply card_le_card_of_injOn (fun n => n/d)
    · intro n hn
      obtain ⟨ht,hn'⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp ht
      exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr
        (by rw [one_mul]; exact Nat.le_of_dvd hl hn'), Nat.div_le_div_right hu⟩
    · intro a ha b hb he
      have ea := Nat.div_mul_cancel (mem_filter.mp ha).2
      have eb := Nat.div_mul_cancel (mem_filter.mp hb).2
      exact ea.symm.trans ((congrArg (· * d) he).trans eb)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  rw [le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)]
  exact_mod_cast (Nat.mul_le_mul_right d h).trans (Nat.div_mul_le_self X d)

def badNumbers (X w : ℕ) := (Icc 1 X).filter (repeated w)

theorem bad_card {X w : ℕ} (hw : 1 ≤ w) (hwX : w ≤ X) :
    ((badNumbers X w).card : ℝ) ≤ (X : ℝ) * (2 * (w:ℝ)⁻¹) := by
  have hs : badNumbers X w ⊆ (Ioc w X).biUnion (fun q => multiple X (q ^ 2)) := by
    intro n hn
    obtain ⟨ht,q,hq,_,hd⟩ := mem_filter.mp hn
    have hh := dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) hd
    have hu := (Nat.le_of_dvd (mem_Icc.mp ht).1 hh).trans (mem_Icc.mp ht).2
    exact mem_biUnion.mpr ⟨q, mem_Ioc.mpr ⟨hq,hu⟩, mem_filter.mpr ⟨ht,hd⟩⟩
  have he := (card_le_card hs).trans card_biUnion_le
  calc
    _ ≤ ∑ q ∈ Ioc w X, ((multiple X (q^2)).card : ℝ) := by exact_mod_cast he
    _ ≤ ∑ q ∈ Ioc w X, (X:ℝ) * density q ^ 2 := by
      refine sum_le_sum fun q hq => ?_
      have hqn : 1 < q := lt_of_le_of_lt hw (mem_Ioc.mp hq).1
      have hqr : (1:ℝ) < q := by exact_mod_cast hqn
      refine (multiple_card X (pow_pos (by omega : 0 < q) 2)).trans ?_
      rw [div_eq_mul_inv, Nat.cast_pow, ← inv_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (Nat.cast_nonneg _)
      exact (inv_le_inv₀ (by positivity) (sub_pos.mpr hqr)).mpr (sub_le_self _ zero_le_one)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (reciprocal_sum hw hwX (Subset.refl _)) (by positivity)

theorem repeated_count {κ : Type*} [Fintype κ] {Ω : Finset (κ → ℕ)}
    {X w : ℕ} {A : ℝ} (hA : 0 < A) (hw : 1 ≤ w) (hwX : w ≤ X)
    (hΩ : ∀ x ∈ Ω, (∏ i, x i) ∈ Icc 1 X) :
    ((Ω.filter (fun x => repeated w (∏ i, x i))).card : ℝ) ≤
      A * (X * (2 * (w:ℝ)⁻¹)) + (X : ℝ) * (1 + Real.log X) ^ (Fintype.card κ ^ 2) / A := by
  let Z := Ω.filter (fun x => repeated w (∏ i, x i))
  let g (x : κ → ℕ) := ∏ i, x i
  have hg (x : κ → ℕ) (hx : x ∈ Z) : g x ∈ badNumbers X w :=
    mem_filter.mpr ⟨hΩ _ (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
  have hp (n : ℕ) (hn : n ∈ badNumbers X w) : 0 < n :=
    (mem_Icc.mp (mem_filter.mp hn).1).1
  have he := count_hyperbola (κ × κ) hp (Nat.zero_lt_one) (X := X)
    (fun _ hn => by rw [one_mul]; exact (mem_Icc.mp (mem_filter.mp hn).1).2)
  rw [Fintype.card_prod, ← sq, Nat.cast_one, div_one] at he
  calc
    _ = ∑ x ∈ Z, (1:ℝ) := by simp [Z]
    _ = ∑ h ∈ badNumbers X w, mult Z g h * 1 := group_sum hg (fun _ => 1)
    _ ≤ ∑ h ∈ badNumbers X w, (A + ((factorizations (κ × κ) h).card : ℝ) / A) := by
      refine sum_le_sum fun h hh => ?_
      rw [mul_one]
      have h1 := mult_le_factorizations (Z := Z) (g := g) (f := id)
        (fun _ _ _ _ h => h) (fun _ _ => rfl) (hp h hh)
      have h2 : (((factorizations κ h).card : ℝ)) ^ 2 ≤ (factorizations (κ × κ) h).card :=
        by exact_mod_cast count_square (ι := κ) (hp h hh)
      refine h1.trans ?_
      rw [← sub_le_iff_le_add', le_div_iff₀ hA]
      nlinarith [sq_nonneg (((factorizations κ h).card : ℝ) - A / 2)]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm _ A, ← sum_div]
      exact add_le_add (mul_le_mul_of_nonneg_left (bad_card hw hwX) hA.le)
        (div_le_div_of_nonneg_right he hA.le)

end BeyondBox.MarkedComparison

namespace BeyondBox.MarkedComparison

variable {ι κ γ β τ : Type*} [Fintype ι] [Fintype κ] [Fintype β]
  {S : Search κ} {Ω : Finset (κ → ℕ)}

namespace Atlas

variable (A : Atlas S Ω ι γ β τ)

theorem defect {D : ℕ → ℝ} {w : ℕ} {B : ℝ} (hw : A.above w)
    (hB : ∀ x ∈ Ω, |D (∏ i, x i)| ≤ B) :
    ∑ b, |∑ x ∈ Ω, D (∏ i, x i) * (A.K x b - A.reduced x b)| ≤
      ((Ω.filter fun x => repeated w (∏ i, x i)).card : ℝ) * B := by
  calc
    _ ≤ ∑ b, ∑ x ∈ Ω, |D (∏ i, x i)| * (A.K x b - A.reduced x b) := by
      refine sum_le_sum fun b _ => (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum fun x _ => le_of_eq (by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (A.reduced_le x b))])
    _ ≤ _ := by
      rw [sum_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_le_sum fun x hx => ?_
      by_cases hn : repeated w (∏ i, x i)
      · rw [ite_eq_left hn, ← mul_sum]
        have ht : ∑ b, (A.K x b - A.reduced x b) ≤ 1 :=
          (sum_le_sum (fun b _ => sub_le_self _ (A.reduced_nonneg x b))).trans (A.row_le x)
        exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans (hB x hx)
      · simp [A.reduced_eq hw hn, hn]

theorem exact_comparison {D : ℕ → ℝ} {X w : ℕ} {P B : ℝ}
    (hw : A.above w) (hw₀ : 1 ≤ w) (hwX : w ≤ X)
    (hΩ : ∀ x ∈ Ω, (∏ i, x i) ∈ Icc 1 X) (hP : 0 < P) (hB₀ : 0 ≤ B)
    (hB : ∀ x ∈ Ω, |D (∏ i, x i)| ≤ B) :
    ∑ b, |∑ x ∈ Ω, D (∏ i, x i) * A.K x b| ≤
      (∑ u ∈ A.index, ((A.cut u).chart (fun _ h => (mem_Icc.mp (hΩ _ h)).1)).discrepancy D) +
      (P * (X * (2 * (w:ℝ)⁻¹)) + (X : ℝ) * (1 + Real.log X) ^ (Fintype.card κ ^ 2) / P) * B := by
  have he := (A.defect hw hB).trans (mul_le_mul_of_nonneg_right
    (repeated_count hP hw₀ hwX hΩ) hB₀)
  refine le_trans ?_ (add_le_add (A.reduced_comparison D (fun _ h => (mem_Icc.mp (hΩ _ h)).1)) he)
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => le_trans (le_of_eq (congrArg abs ?_)) (abs_add_le _ _)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  ring

end Atlas

end BeyondBox.MarkedComparison
