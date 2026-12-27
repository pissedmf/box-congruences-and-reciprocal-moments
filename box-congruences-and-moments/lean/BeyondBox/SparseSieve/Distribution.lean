module

public import BeyondBox.SparseSieve.Lattice

/-!
# Distribution-level error with divisor control on difference vectors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open SignedTest

variable {q₀ q₁ : ℕ} {v : ℤ × ℤ} {H T X B : ℝ}

theorem nonvanishing (hq : q₀.Coprime q₁) (hH : H < (q₀:ℝ)) (hv : v ≠ 0)
    (hy : |(v.2:ℝ)| ≤ H) : signedForm q₀ q₁ v ≠ 0 := by
  intro he
  unfold signedForm at he
  have hd : (q₀:ℤ) ∣ v.2 := by
    apply hq.isCoprime.dvd_of_dvd_mul_right
    exact ⟨-v.1,by linarith⟩
  have hh := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    rw [Int.natAbs_natCast,← Int.ofNat_lt,Int.natCast_natAbs]
    exact_mod_cast hy.trans_lt hH)
  have hpos : 0 < (q₀:ℝ) := (abs_nonneg _).trans_lt (hy.trans_lt hH)
  have hq₀ : (q₀:ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [hh,zero_mul,add_zero] at he
  exact hv (Prod.ext ((mul_eq_zero.mp he).resolve_right hq₀) hh)

theorem linear_size (hx : |(v.1:ℝ)| ≤ H) (hy : |(v.2:ℝ)| ≤ H) :
    ((signedForm q₀ q₁ v).natAbs:ℝ) ≤ H * ((q₀:ℝ) + q₁) := by
  rw [Nat.cast_natAbs,Int.cast_abs,signedForm,Int.cast_add,Int.cast_mul,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast,mul_add]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg q₀ : (0:ℝ) ≤ q₀),
    abs_of_nonneg (Nat.cast_nonneg q₁ : (0:ℝ) ≤ q₁)]
  exact add_le_add (mul_le_mul_of_nonneg_right hx (by positivity))
    (mul_le_mul_of_nonneg_right hy (by positivity))

theorem short_distribution (hq : q₀.Coprime q₁) (hH : H < (q₀:ℝ))
    (hX : H * ((q₀:ℝ)+q₁) ≤ X) (hB : 0 ≤ B) (hb : DivBound X B)
    (S : Finset ℕ)
    (t : ℕ → ℝ) (ht : ∀ d ∈ S, 1 ≤ t d ∧ short q₀ q₁ d (t d))
    (u : ℝ) (hu : 0 < u) (hu' : u ≤ H) :
    ((S.filter fun d => t d ≤ u).card:ℝ) ≤ 9*B*u^2 + 0*u := by
  rw [zero_mul,add_zero]
  by_cases hu₁ : 1 ≤ u
  · let V := (window u ×ˢ window u).erase (0:ℤ × ℤ)
    have hc : (V.card:ℝ) ≤ 9*u^2 := by
      refine le_trans (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) ?_
      rw [card_product,Nat.cast_mul,← sq]
      exact (pow_le_pow_left₀ (by positivity) ((card_window hu.le).trans
        (by linarith : 2*u+1 ≤ 3*u)) 2).trans_eq (by ring)
    have hmem (v : ℤ × ℤ) (hv : v ∈ V) :
        signedForm q₀ q₁ v ≠ 0 ∧ ((signedForm q₀ q₁ v).natAbs:ℝ) ≤ X := by
      obtain ⟨hn,h⟩ := mem_erase.mp hv
      rw [mem_product,mem_window hu.le,mem_window hu.le] at h
      exact ⟨nonvanishing hq hH hn (h.2.trans hu'),
        (linear_size (h.1.trans hu') (h.2.trans hu')).trans hX⟩
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right hc hB).trans_eq
      (by ring : 9*u^2*B = 9*B*u^2))
    refine cover_bound (fun v => (signedForm q₀ q₁ v).natAbs.divisors) ?_ ?_
    · intro d hd
      obtain ⟨hd,hle⟩ := mem_filter.mp hd
      obtain ⟨v,hv,hn,h₁,h₂⟩ := (ht d hd).2
      have hi : v ∈ V := mem_erase.mpr ⟨hn,mem_product.mpr
        ⟨(mem_window hu.le).mpr (h₁.trans hle),(mem_window hu.le).mpr (h₂.trans hle)⟩⟩
      exact ⟨v,hi,Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hv,
        (Int.natAbs_pos.mpr (hmem _ hi).1).ne'⟩⟩
    · exact fun v hv => hb _ (Int.natAbs_pos.mpr (hmem v hv).1) (hmem v hv).2
  · have he : (S.filter fun d => t d ≤ u) = ∅ :=
      filter_eq_empty_iff.mpr fun d hd h => hu₁ ((ht d hd).1.trans h)
    rw [he,card_empty,Nat.cast_zero]
    positivity

/-- A total variation estimate with no divisor weights. Marked lists use the
same total budget through `sum_marked_cost`. -/
theorem distribution_cost (hT : 0 < T) (hq : q₀.Coprime q₁)
    (hH₀ : 0 < H) (hH : H < (q₀:ℝ))
    (hX : H * ((q₀:ℝ)+q₁) ≤ X) (hB : 0 ≤ B) (hb : DivBound X B) :
    cost (grid T) (form q₀ q₁) (T*T) (H*H) 1 ≤
      1000 * (H*H + T * (H + 36*B*H)) := by
  let S := Icc 1 ⌊H*H⌋₊
  have he (d : ℕ) (hd : d ∈ S) := divisor_discrepancy hT hq (mem_Icc.mp hd).1
  choose! t ht hs hr using he
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt H (by norm_num : (1:ℝ)<2)
  have ht' (d) (hd : d ∈ S) : H / 2^k ≤ t d :=
    ((div_le_one (by positivity : (0:ℝ)<2^k)).mpr hk.le).trans (ht d hd)
  have hdy := dyadic S t (by positivity : 0 ≤ 9*B) hH₀ ht'
    (short_distribution hq hH hX hB hb S t (fun d h => ⟨ht d h,hs d h⟩))
  have hc : (S.card:ℝ) ≤ H*H := by
    unfold S
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have hv : ∑ d ∈ S, 1/t d ≤ H + 36*B*H := by
    have hc' : (S.card:ℝ)/H ≤ H := (div_le_iff₀ hH₀).mpr hc
    linarith
  rw [cost_one]
  refine le_trans (sum_le_sum hr) ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add hc (mul_le_mul_of_nonneg_left hv hT.le))
    (by norm_num)

end BeyondBox.SparseSieve
