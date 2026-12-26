module

public import BeyondBox.Hyperbola.Error

/-!
# Comparison on a box when the residue has small common divisor
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Endpoint
open scoped Topology

namespace Hyperbola

variable {a h : ℤ} {q d j b u v m n : ℕ} {x X y Y U V Z C : ℝ}

theorem Range.divisors (r : Range Z C q) (hd : d ∣ q) :
    (d.divisors.card:ℝ) ≤ Z := by
  exact le_trans (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd r.pos.ne' hd))) r.tau

theorem finite_error {ι : Type*} (s : Finset ι) (f : ι → ℝ) {L T : ℝ} (hl : 0 ≤ L)
    (hs : (s.card:ℝ) ≤ T) (hf : ∀ i ∈ s, |f i| ≤ L) :
    |∑ i ∈ s, f i| ≤ T*L := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ hf).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs hl

theorem good (hu : Supply Z) (r : Range Z C q) (ha : IsCoprime a (q:ℤ))
    (he : (common h q:ℝ) ≤ Z^110)
    (hx : 0 ≤ x) (hX : x ≤ X) (ht : X ≤ C*Z^200)
    (hy : 0 ≤ y) (hY : y ≤ Y) (hv : Y ≤ C*Z^200) :
    |count a h q x X y Y -
      ((X-x)/q*((Y-y)/q))*count a h q 0 q 0 q| ≤ 8*C^2*Z^161 := by
  have hz := zero_le_one.trans r.one
  have hp : 0 ≤ (q:ℝ) := Nat.cast_nonneg _
  rw [transform (h:=h) rfl r.pos ha hx (hx.trans hX) hy (hy.trans hY),
    transform (h:=h) rfl r.pos ha le_rfl hp le_rfl hp]
  simp only [mul_sum,← sum_sub_distrib]
  rw [show 8*C^2*Z^161 = Z*(Z*(8*C^2*Z^159)) by ring]
  apply finite_error _ _ (by positivity) (r.divisors (right_dvd h q))
  intro j hj
  have hd := (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hj)).trans (right_dvd h q)
  apply finite_error _ _ (by positivity) (r.divisors hd)
  intro b hb
  exact term hu r rfl he a hx hX ht hy hY hv hj hb

end Hyperbola

end BeyondBox.Pairs
