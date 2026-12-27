module

public import BeyondBox.AdjacentWeights.Pairs
public import BeyondBox.AdjacentWeights.Fourier

/-!
# Aligning the pairs to obtain the unconditional obstruction
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.AdjacentWeights

section
open Real BeyondBox.Pairs.Targets

variable {q H K X : ℕ} [Fact q.Prime] {c : ZMod q} {P D : ℝ}

def sign (t : ℝ) := if 0 ≤ t then (1 : ℝ) else -1

theorem sign_values (t : ℝ) : sign t = 1 ∨ sign t = -1 := by
  unfold sign
  split <;> simp

theorem sign_mul (t : ℝ) : sign t * t = |t| := by
  unfold sign
  split
  · rename_i h
    rw [one_mul,abs_of_nonneg h]
  rename_i h
  rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]

theorem real_pair (c : ZMod q) (H K k : ℕ) (b : ℕ → ℝ) :
    (amp c H K (paired H b) k).re = ∑ j ∈ Icc 1 (H/2), b j * diff c K j k := by
  simp only [amp,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  rw [pair_sum]
  apply sum_congr rfl
  intro j hj
  rw [diff,contrast,show 2*j-1+1 = 2*j by have := mem_Icc.mp hj; omega]

theorem align (c : ZMod q) (H K X : ℕ) (e : ℕ → ℝ) :
    ∃ b : ℕ → ℝ, (∀ j, b j = 1 ∨ b j = -1) ∧
      ∑ j ∈ Icc 1 (H/2), |form X (diff c K j) e| =
        ∑ k ∈ Icc 1 X, e k * (amp c H K (paired H b) k).re := by
  let b := fun j => sign (form X (diff c K j) e)
  refine ⟨b,fun _ => sign_values _,?_⟩
  simp only [real_pair,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sign_mul,form,mul_sum]
  exact sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem amp_energy (s : Scale q H K P) (hX : (X : ℝ) ≤ P^11)
    (hx : P^11 ≤ 12*(X : ℝ)) (hd : DivBound q D) (hD : D ≤ P) (hc : c ≠ 0) :
    ∃ b : ℕ → ℝ, (∀ j, b j = 1 ∨ b j = -1) ∧
      P^49 / 256000000 ≤ ∑ k ∈ Icc 1 X, ‖amp c H K (paired H b) k‖^2 := by
  obtain ⟨e,he,h⟩ := shared_signs s hX hx hd hD hc
  obtain ⟨b,hb,ha⟩ := align c H K X e
  rw [ha] at h
  have hp := s.pos
  have ht := (pow_le_pow_left₀ (by positivity) h 2).trans
    (sum_mul_sq_le_sq_mul_sq (Icc 1 X) e (fun k => (amp c H K (paired H b) k).re))
  have h₁ (k) : e k ^ 2 = 1 := by rcases he k with h'|h' <;> simp [h']
  simp only [h₁,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_one] at ht
  have h₂ (k : ℕ) :
      (amp c H K (paired H b) k).re^2 ≤ ‖amp c H K (paired H b) k‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  refine ⟨b,hb,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < P^11 by positivity)
  exact (le_of_eq (by ring : P^11 * (P^49 / 256000000) = (P^30 / 16000)^2)).trans
    (ht.trans (mul_le_mul hX (sum_le_sum fun _ _ => h₂ _)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))

end

section
open Real BeyondBox.Pairs.Targets

variable {q H K X : ℕ} [Fact q.Prime] {c : ZMod q} {P D : ℝ}

private theorem small_block (s : Scale q H K P) (hX : 6 * (X : ℝ) ≤ P^11)
    (b : ℕ → ℝ) :
    (P^20/4)^2 * (∑ k ∈ Icc 1 X, ‖amp c H K b k‖^2) ≤
      ∑ k ∈ univ.erase (0 : ZMod q), spec c H K b k := by
  have hp := s.pos
  have hX' : X < q := by
    have ht : (X : ℝ) < q := by
      rw [s.eq]
      exact (show (X : ℝ) ≤ P^11 by linarith [show 0 ≤ (X : ℝ) by positivity]).trans_lt
        (pow_lt_pow_right₀ s.big (by decide))
    exact_mod_cast ht
  let f := fun k : ℕ => (k : ZMod q)
  have hin : Set.InjOn f ↑(Icc 1 X) := by
    intro i hi j hj e
    have hi' := (mem_Icc.mp hi).2.trans_lt hX'
    have hj' := (mem_Icc.mp hj).2.trans_lt hX'
    simpa only [f,ZMod.val_natCast_of_lt hi',ZMod.val_natCast_of_lt hj'] using congrArg ZMod.val e
  have hs : (Icc 1 X).image f ⊆ univ.erase (0 : ZMod q) := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    exact mem_erase.mpr ⟨cast_ne h₁ (h₂.trans_lt hX'),mem_univ _⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := spec c H K b) hs
    (fun _ _ _ => spec_nonneg _ _ _ _ _))
  rw [sum_image hin,mul_sum]
  apply sum_le_sum
  intro k hk
  have hk' : (k : ℝ) ≤ X := Nat.cast_le.mpr (mem_Icc.mp hk).2
  have hcl : close (f k) X := ⟨k,by rw [Int.cast_natCast,Nat.abs_cast]; exact hk',
    by rw [Int.cast_natCast]⟩
  have he : 6 * (X : ℝ) * H ≤ q := by
    rw [s.eq]
    exact (mul_le_mul hX s.hh (by positivity) (by positivity)).trans (le_of_eq (by ring))
  have hb : P^20/4 ≤ ‖progression (f k) H‖ :=
    (show P^20/4 ≤ (H : ℝ)/2 by linarith [s.hl]).trans
      ((arc_lower hcl he).trans (Complex.re_le_norm _))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2) (sq_nonneg _)

/-- The obstruction is unconditional and holds for every nonzero multiplier. -/
theorem obstruction (s : Scale q H K P) (hd : DivBound q D) (hD : D ≤ P) (hc : c ≠ 0) :
    ∃ b : ℕ → ℝ, (∀ j, b j = 1 ∨ b j = -1) ∧
      P^9 / 4096000000 ≤ variance c H K (paired H b) := by
  let X := ⌊P^11/6⌋₊
  have hp := s.pos
  have hX : 6 * (X : ℝ) ≤ P^11 := by
    unfold X
    linarith [Nat.floor_le (show 0 ≤ P^11/6 by positivity)]
  have hX' : (X : ℝ) ≤ P^11 := by linarith [Nat.cast_nonneg (α := ℝ) X]
  have hx : P^11 ≤ 12 * (X : ℝ) := by
    have := pow_le_pow_right₀ s.one (show 1 ≤ 11 by decide)
    rw [pow_one] at this
    unfold X
    linarith [s.large,Nat.lt_floor_add_one (P^11/6)]
  obtain ⟨b,hb,hm⟩ := amp_energy s hX' hx hd hD hc
  refine ⟨b,hb,?_⟩
  have hq := s.qp
  have hk := s.kp
  rw [parseval,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (small_block s hX (paired H b))
  calc
    _ ≤ P^9 / 4096000000 * ((P^31)^2 * (P^9)^2) := by
      rw [s.eq]
      gcongr
      exact s.kh
    _ = (P^20/4)^2 * (P^49 / 256000000) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (sq_nonneg _)

end

end BeyondBox.AdjacentWeights
