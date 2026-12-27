module

public import BeyondBox.CrossBoxes.Window

/-!
# A disjoint multiplicative grid with an exact final coordinate
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.CrossBoxes


abbrev Index (k : ℕ) (R : ℝ) := Fin k → Fin (width R)

variable {k : ℕ} {R : ℝ}

/-- Choose k dyadic axes independently and close the product with the last factor. -/
def scales (v : Index k R) : Fin (k+1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun i => axis k R (v i)) (R / ∏ i, axis k R (v i))

theorem scales_first (v : Index k R) (i : Fin k) :
    scales v i.castSucc = axis k R (v i) :=
  Fin.snoc_castSucc ..

theorem scales_last (v : Index k R) :
    scales v (Fin.last k) = R / ∏ i, axis k R (v i) :=
  Fin.snoc_last ..

theorem partial_pos (v : Index k R) : 0 < ∏ i, axis k R (v i) :=
  prod_pos fun _ _ => axis_pos ..

theorem scales_pos (h : 0 < R) (v : Index k R) (i : Fin (k+1)) : 0 < scales v i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [scales_last]
    exact div_pos h (partial_pos v)
  rw [scales_first]
  exact axis_pos ..

theorem scales_prod (v : Index k R) : ∏ i, scales v i = R := by
  simp only [Fin.prod_univ_castSucc,scales_first,scales_last]
  exact mul_div_cancel₀ _ (partial_pos v).ne'

theorem scales_dyadic (v : Index k R) (i : Fin (k+1)) (hi : i.val+1 < k+1) :
    ∃ j : ℕ, scales v i = (2:ℝ)^j := by
  let a : Fin k := ⟨i.val,by omega⟩
  have ha : a.castSucc = i := Fin.ext rfl
  refine ⟨start k R + (v a).val, ?_⟩
  rw [← ha,scales_first]
  rfl

theorem scales_separate {v w : Index k R} (z : Fin (k+1) → ℝ)
    (hv : ∀ i, scales v i ≤ z i ∧ z i < 2 * scales v i)
    (hw : ∀ i, scales w i ≤ z i ∧ z i < 2 * scales w i) : v = w := by
  funext i
  have hi := hv i.castSucc
  have hj := hw i.castSucc
  rw [scales_first] at hi hj
  exact axis_disjoint k hi hj

theorem scales_injective (h : 0 < R) : Function.Injective (scales (k:=k) (R:=R)) := by
  intro v w hvw
  have hp : ∀ i, scales v i ≤ scales v i ∧ scales v i < 2 * scales v i :=
    fun i => ⟨le_rfl, by linarith [scales_pos h v i]⟩
  exact scales_separate (scales v) hp (by rw [← hvw]; exact hp)

/-- The last coordinate absorbs the sum of k rounding errors. -/
theorem last_tolerance (hk : k+1 ≤ 3) (hp : 0 < R) (hR : 400 * log 2 ≤ log R)
    (v : Index k R) :
    |log (scales v (Fin.last k)) - log R / ((k:ℝ)+1)| ≤ log R/100 := by
  let m := log R / ((k:ℝ)+1)
  have he : ((k:ℝ)+1)*m = log R := mul_div_cancel₀ _ (by positivity)
  have hl := log_pos_of_large hR
  have hk' : (k:ℝ) ≤ 2 := by exact_mod_cast (by omega : k ≤ 2)
  have hh : log (scales v (Fin.last k)) - m =
      -(∑ i, (log (axis k R (v i)) - m)) := by
    rw [scales_last,log_div hp.ne' (partial_pos v).ne',
      log_prod (fun i _ => (axis_pos k R (v i)).ne'),sum_sub_distrib,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith
  calc
    |log (scales v (Fin.last k)) - m| = |∑ i, (log (axis k R (v i)) - m)| := by
      rw [hh,abs_neg]
    _ ≤ ∑ i, |log (axis k R (v i)) - m| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : Fin k, log R / 200 := sum_le_sum fun _ _ => axis_tolerance k hR _
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_right hk' hl.le]

theorem scales_tolerance (hk : k+1 ≤ 3) (hp : 0 < R) (hR : 400 * log 2 ≤ log R)
    (v : Index k R) (i : Fin (k+1)) :
    |log (scales v i) - log R / ((k:ℝ)+1)| ≤ log R/100 := by
  refine Fin.lastCases (last_tolerance hk hp hR v) (fun j => ?_) i
  rw [scales_first]
  exact (axis_tolerance _ hR _).trans (by linarith [log_pos_of_large hR])

end BeyondBox.CrossBoxes
