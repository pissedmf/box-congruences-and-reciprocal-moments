module

public import BeyondBox.Statistics.Family

/-!
# Few integers fail one of the simultaneous prime tests
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Sieve PrimeBins ArithmeticFunction
open scoped ContDiff

namespace Size

variable {q δ C : ℝ}

variable {X p r : ℕ} {S : Finset ℕ}

def reject (X : ℕ) (q : ℝ) :=
  high X q ∪ univ.biUnion (fun j : Family => bad X q (family X q j))

def fewBad (X : ℕ) (q : ℝ) := (segmentN X).filter (fun u => ¬Typical q u)

namespace Ready

variable (h : Ready X q) (hm : Mertens)
include h hm

theorem valid (j : Family) :
    (∀ p ∈ family X q j, Nat.Prime p) ∧
    (family X q j).card ≤ X ∧ mass (family X q j) ≤ 20000*q := by
  rcases j with _|(_|j)
  · exact ⟨fun _ h => small_prime h,small_card X,by rw [family]; linarith [h.mean,h.one]⟩
  · exact ⟨fun _ h => prime (q := q) h,h.medium_le,by
      rw [family]; linarith [(abs_le.mp (total hm (by linarith [h.large] : 20 ≤ q))).2,h.one]⟩
  have hs := covers (by linarith [h.one] : 0 ≤ q) j
  rw [family]
  exact ⟨fun _ hp => prime (hs hp),(card_le_card hs).trans h.medium_le,
    by linarith [(abs_le.mp (h.bin_mass hm j)).2,h.one]⟩

theorem subset : fewBad X q ⊆ reject X q := by
  intro n hn
  rw [fewBad,mem_filter] at hn
  rw [reject,mem_union,mem_biUnion]
  by_contra hno
  have hlo : (cardFactors n:ℝ) - distinct (smallPrimes X) n < 0.1*q := by
    exact lt_of_not_ge fun hh => hno (.inl (mem_filter.mpr ⟨hn.1,hh⟩))
  have he (j : Family) :
      |distinct (family X q j) n - mass (family X q j)| < 0.0001*q :=
    lt_of_not_ge fun hh => hno (.inr
      ⟨j,mem_univ _,mem_filter.mpr ⟨hn.1,hh⟩⟩)
  apply hn.2
  refine ⟨?_,?_,?_⟩
  · have ha := (abs_lt.mp (he none)).2
    rw [family] at ha
    linarith [h.mean,h.one]
  · have ha := (abs_lt.mp (he (some none))).1
    rw [family] at ha
    linarith [(abs_le.mp (total hm (by linarith [h.large] : 20 ≤ q))).1,h.large]
  intro j
  have ha := (abs_lt.mp (he (some (some j)))).1
  rw [family] at ha
  linarith [(abs_le.mp (h.bin_mass hm j)).1,h.large]

theorem discard : ((fewBad X q).card:ℝ) * q ≤ 100000000000000000 * X := by
  have hh (j : Family) (_ : j ∈ univ) :
      ((bad X q (family X q j)).card:ℝ)*q ≤ 6000000000000 * X := by
    obtain ⟨hp,hx,ha⟩ := h.valid hm j
    exact bad_bound (by linarith [h.one]) hp hx ha
  have he := sum_le_sum hh
  rw [sum_const,card_univ,family_card,nsmul_eq_mul,← sum_mul] at he
  have hc : (fewBad X q).card ≤ (high X q).card +
      ∑ j : Family, (bad X q (family X q j)).card :=
    (card_le_card (h.subset hm)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have hc' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc)
    (show 0 ≤ q by linarith [h.one])
  rw [Nat.cast_add,Nat.cast_sum,add_mul] at hc'
  push_cast at he
  linarith [high_bound X q,Nat.cast_nonneg (α := ℝ) X]

end Ready

end Size

end BeyondBox.Pairs
