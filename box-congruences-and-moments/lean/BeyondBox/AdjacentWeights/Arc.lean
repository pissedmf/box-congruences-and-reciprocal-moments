module

public import BeyondBox.AdjacentWeights.Joint
public import BeyondBox.Targets.Geometric

/-!
# Close returns and bounds for interval transforms
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.AdjacentWeights

section
variable {q K X : ℕ} [NeZero q] {P : ℝ}

/-- Frequencies placing the first denominator in a short arc. -/
def near (x : ZMod q) (K X : ℕ) :=
  (Icc 1 X).filter fun k : ℕ => close (x*(k : ZMod q)) ((q : ℝ) / (12*K))

private def bucket (x : ZMod q) (K j : ℕ) :=
  ⌊12 * (K : ℝ) * (x * (j : ZMod q)).val / q⌋₊

private theorem bucket_mem (x : ZMod q) (hK : 0 < K) (j : ℕ) :
    bucket x K j ∈ range (12*K) := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  rw [bucket,mem_range,Nat.floor_lt (by positivity),div_lt_iff₀ hq,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (ZMod.val_lt _)) (by positivity)

private theorem common_bucket (x : ZMod q) (hK : 0 < K) {i j : ℕ} (h : i < j) (hj : j ≤ X)
    (e : bucket x K i = bucket x K j) : j-i ∈ near x K X := by
  let a := (x * (i : ZMod q)).val
  let b := (x * (j : ZMod q)).val
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.sub_pos_of_lt h,(Nat.sub_le _ _).trans hj⟩,
    (b : ℤ) - a,?_,?_⟩
  · have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
    have ha : 0 ≤ 12 * (K : ℝ) * a / q := by positivity
    have hb : 0 ≤ 12 * (K : ℝ) * b / q := by positivity
    have hc : ⌊12 * (K : ℝ) * a / q⌋₊ = ⌊12 * (K : ℝ) * b / q⌋₊ := e
    have h₁ := (le_div_iff₀ hq).mp (Nat.floor_le ha)
    have h₂ := (le_div_iff₀ hq).mp (Nat.floor_le hb)
    have h₃ := (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one (12*(K:ℝ)*a/q))
    have h₄ := (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one (12*(K:ℝ)*b/q))
    rw [hc] at h₁ h₃
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,abs_le,← neg_div]
    constructor
    · rw [div_le_iff₀ (by positivity)]
      linarith
    rw [le_div_iff₀ (by positivity)]
    linarith
  unfold a b
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val,Nat.cast_sub h.le,mul_sub]

private theorem fibre (x : ZMod q) (hK : 0 < K) (X b : ℕ) :
    ((Icc 1 X).filter fun i => bucket x K i = b).card ≤ 1 + 2 * (near x K X).card := by
  let s := (Icc 1 X).filter fun i => bucket x K i = b
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi⟩ := hs
    obtain ⟨h₁,e⟩ := mem_filter.mp hi
    let t := near x K X
    have hsub : s ⊆ insert i ((t.image (i + ·)) ∪ t.image (i - ·)) := by
      intro j hj
      obtain ⟨h₂,f⟩ := mem_filter.mp hj
      rw [mem_insert,mem_union]
      rcases lt_trichotomy i j with h|h|h
      · exact Or.inr (Or.inl (mem_image.mpr ⟨j-i,
          common_bucket x hK h (mem_Icc.mp h₂).2 (e.trans f.symm),by omega⟩))
      · exact Or.inl h.symm
      exact Or.inr (Or.inr (mem_image.mpr ⟨i-j,
        common_bucket x hK h (mem_Icc.mp h₁).2 (f.trans e.symm),by omega⟩))
    apply (card_le_card hsub).trans
    refine (card_insert_le _ _).trans ?_
    have hU := card_union_le (t.image (i + ·)) (t.image (i - ·))
    have hL : (t.image (i + ·)).card ≤ t.card := card_image_le
    have hR : (t.image (i - ·)).card ≤ t.card := card_image_le
    change _ ≤ 1 + 2 * t.card
    omega
  change s.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
  exact Nat.zero_le _

/-- A single large bucket already gives many distinct differences. -/
theorem many_near {H : ℕ} (s : Scale q H K P) (hX : P^11 ≤ 12*(X : ℝ)) (x : ZMod q) :
    P^2 / 400 ≤ ((near x K X).card : ℝ) := by
  have hK : 0 < K := by exact_mod_cast s.kp
  have h := cover_bound (Icc 1 X) (range (12*K))
    (fun b => (Icc 1 X).filter fun i => bucket x K i = b)
    (fun i hi => ⟨_,bucket_mem x hK i,mem_filter.mpr ⟨hi,rfl⟩⟩)
    (B := 1 + 2 * ((near x K X).card : ℝ)) (fun b _ => by exact_mod_cast fibre x hK X b)
  rw [Nat.card_Icc,Nat.add_sub_cancel,card_range,Nat.cast_mul,Nat.cast_ofNat] at h
  have hp := s.pos
  have h₁ : P^11 ≤ 12 * (12 * P^9 * (1 + 2 * ((near x K X).card : ℝ))) :=
    hX.trans (mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.kh (by positivity))
        (by positivity))) (by positivity))
  have h₂ : P^2 ≤ 144 * (1 + 2 * ((near x K X).card : ℝ)) := by
    apply le_of_mul_le_mul_left _ (show 0 < P^9 by positivity)
    linarith
  have hm : 1000 ≤ P^2 := by nlinarith [s.large]
  linarith

end

section
open Real BeyondBox.Pairs.Targets BeyondBox.Pairs.Size

variable {q H K X : ℕ} [NeZero q] {P R : ℝ}

theorem char_lower {z : ℤ} (h : 6*|(z : ℝ)| ≤ q) :
    (1 : ℝ) / 2 ≤ (char (z : ZMod q)).re := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hc : char (z : ZMod q) = Complex.exp (↑(2*π*z/q) * Complex.I) := by
    rw [char,ZMod.stdAddChar_apply,ZMod.toCircle_intCast]
    push_cast
    ring_nf
  rw [hc,Complex.exp_ofReal_mul_I_re,← cos_pi_div_three,← Real.cos_abs (2*π*(z : ℝ)/q)]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
  rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by positivity : 0 < 2*π),
    div_le_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_left h pi_pos.le]

theorem arc_lower {x : ZMod q} (hc : close x R) (h : 6 * R * K ≤ q) :
    (K : ℝ)/2 ≤ (progression x K).re := by
  obtain ⟨z,hz,rfl⟩ := hc
  have hR := (abs_nonneg _).trans hz
  rw [progression,Complex.re_sum]
  calc
    _ = ∑ _j ∈ segmentN K, (1 : ℝ)/2 := by rw [sum_const,nsmul_eq_mul,segment_card]; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      have hK := (mem_Icc.mp hj).2
      rw [← Int.cast_natCast,← Int.cast_mul]
      apply char_lower
      rw [Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast,← mul_assoc]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hz (by positivity))
        (Nat.cast_le.mpr hK) (by positivity) (by positivity)).trans h

theorem not_close {x : ZMod q} (h : ¬ close x R) :
    R < (x.val : ℝ) ∧ R < ((q - x.val : ℕ) : ℝ) := by
  constructor
  · by_contra! hl
    exact h ⟨x.val,by rwa [Int.cast_natCast,Nat.abs_cast],by rw [Int.cast_natCast,ZMod.natCast_zmod_val]⟩
  by_contra! hl
  refine h ⟨-((q - x.val : ℕ) : ℤ),by rwa [Int.cast_neg,Int.cast_natCast,abs_neg,Nat.abs_cast],?_⟩
  rw [Int.cast_neg,Int.cast_natCast,Nat.cast_sub (ZMod.val_lt x).le,
    ZMod.natCast_self,ZMod.natCast_zmod_val,zero_sub,neg_neg]

theorem distant {x : ZMod q} (h : ¬ close x R) (hr : 0 < R) (n : ℕ) :
    ‖progression x n‖ ≤ 2 * (q : ℝ) / R := by
  obtain ⟨h₁,h₂⟩ := not_close h
  have hv : 0 < x.val := by exact_mod_cast hr.trans h₁
  have he := geometric (q := q) (mem_Ico.mpr ⟨hv,ZMod.val_lt x⟩) n
  rw [ZMod.natCast_zmod_val,weight] at he
  exact he.trans ((add_le_add (div_le_div_of_nonneg_left (by positivity) hr h₁.le)
    (div_le_div_of_nonneg_left (by positivity) hr h₂.le)).trans (le_of_eq (by ring)))

theorem prog_le (x : ZMod q) (n : ℕ) : ‖progression x n‖ ≤ n := by
  simpa only [progression,unit,sum_const,nsmul_eq_mul,mul_one,segment_card] using
    norm_sum_le (segmentN n) (fun j => char (x*(j : ZMod q)))

end

end BeyondBox.AdjacentWeights
