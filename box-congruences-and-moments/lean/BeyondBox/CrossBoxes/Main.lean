module

public import BeyondBox.CrossBoxes.Grid

/-!
# Balanced dyadic modulus boxes for the transition estimate
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.CrossBoxes


variable {n : ℕ} {R x : ℝ}

private theorem axis_bounds (hn : 1 ≤ n) (hn' : n ≤ 3) (hp : 0 < R)
    (hR : 400 * log 2 ≤ log R) (hx : 0 < x)
    (ht : |log x - log R / n| ≤ log R/100) :
    |log x / log R - 1/(n:ℝ)| < 0.02 ∧ R^(1/4:ℝ) ≤ x ∧
    (2 ≤ n → 2 * x ≤ R^(0.55:ℝ)) := by
  have hl := log_pos_of_large hR
  have hn0 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn3 : (n:ℝ) ≤ 3 := by exact_mod_cast hn'
  have hnp : (0:ℝ) < n := by linarith
  have hh := abs_le.mp ht
  refine ⟨?_,?_,?_⟩
  · have h : log x/log R - 1/(n:ℝ) = (log x - log R/n)/log R := by field_simp
    rw [h,abs_div,abs_of_pos hl,div_lt_iff₀ hl]
    linarith
  · rw [← log_le_log_iff (rpow_pos_of_pos hp _) hx,log_rpow hp]
    linarith [div_le_div_of_nonneg_left hl.le hnp hn3]
  intro hn2
  have hn2' : (2:ℝ) ≤ n := by exact_mod_cast hn2
  rw [← log_le_log_iff (by positivity) (rpow_pos_of_pos hp _),
    log_mul (by norm_num) hx.ne',log_rpow hp]
  linarith [div_le_div_of_nonneg_left hl.le (by norm_num : (0:ℝ) < 2) hn2']

/-- The starts on the first n-1 axes are dyadic. The final axis enforces
the exact product and all logarithmic proportions lie strictly inside the window. -/
structure Balanced (R M : ℝ) (x : Fin n → ℝ) : Prop where
  product : (∏ i, x i) = R
  large : ∀ i, 0 < x i ∧ M ≤ x i
  small : 2 ≤ n → ∀ i, 2 * x i ≤ R^(0.55:ℝ)
  dyadic : ∀ i : Fin n, i.val+1 < n → ∃ j : ℕ, x i = (2:ℝ)^j
  ratio : ∀ i, |log (x i)/log R - 1/(n:ℝ)| < 0.02

/-- Integer tuples can occur in at most one of these half-open boxes. -/
def Separated (I : Finset (Fin n → ℝ)) :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ z : Fin n → ℕ,
    (∀ i, x i ≤ (z i:ℝ) ∧ (z i:ℝ) < 2*x i) →
    (∀ i, y i ≤ (z i:ℝ) ∧ (z i:ℝ) < 2*y i) → x = y

theorem balanced_boxes (hn : 1 ≤ n) (hn' : n ≤ 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℝ, ∀ᶠ R : ℝ in atTop,
      ∃ I : Finset (Fin n → ℝ), c * log R ^ (n-1) ≤ (I.card:ℝ) ∧
        (∀ x ∈ I, Balanced R M x) ∧ Separated I := by
  cases n with
  | zero => omega
  | succ k =>
    have ht := ltwo
    refine ⟨(1/(400*log 2))^k,by positivity,fun M => ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ),
      tendsto_log_atTop.eventually (eventually_ge_atTop (400 * log 2)),
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually (eventually_ge_atTop M)]
      with R hp hR hM
    let I := univ.image (scales (k:=k) (R:=R))
    refine ⟨I,?_,?_,?_⟩
    · have hcard : I.card = width R ^ k := by
        unfold I
        rw [card_image_of_injective _ (scales_injective hp),
          card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
      rw [hcard,Nat.cast_pow,Nat.succ_sub_one,← mul_pow]
      have hl := log_pos_of_large hR
      exact pow_le_pow_left₀ (by positivity) (width_lower hR) _
    · intro x hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      have hb := fun i => axis_bounds hn hn' hp hR (scales_pos hp v i)
        (by simpa only [Nat.cast_succ] using scales_tolerance hn' hp hR v i)
      exact ⟨scales_prod v,fun i => ⟨scales_pos hp v i,hM.trans (hb i).2.1⟩,
        fun h i => (hb i).2.2 h,scales_dyadic v,fun i => (hb i).1⟩
    intro x hx y hy z h₁ h₂
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    exact congrArg scales (scales_separate (fun i => (z i:ℝ)) h₁ h₂)

/-- Interface for summing the local mean estimates over disjoint boxes. -/
theorem boxes (hn : 1 ≤ n) (hn' : n ≤ 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℝ, ∀ᶠ R : ℝ in atTop, ∃ I : Finset (Fin n → ℝ),
      c * Real.log R ^ (n-1) ≤ (I.card:ℝ) ∧
      (∀ x ∈ I, (∏ i, x i) = R ∧ (∀ i, 0 < x i ∧ M ≤ x i) ∧
        (2 ≤ n → ∀ i, 2 * x i ≤ R^(0.55:ℝ))) ∧
      (∀ x ∈ I, ∀ y ∈ I, ∀ z : Fin n → ℕ,
        (∀ i, x i ≤ (z i:ℝ) ∧ (z i:ℝ) < 2*x i) →
        (∀ i, y i ≤ (z i:ℝ) ∧ (z i:ℝ) < 2*y i) → x = y) := by
  obtain ⟨c,hc,h⟩ := balanced_boxes hn hn'
  refine ⟨c,hc,fun M => (h M).mono ?_⟩
  rintro R ⟨I,hI,hx,hs⟩
  exact ⟨I,hI,fun x hi => ⟨(hx x hi).product,(hx x hi).large,(hx x hi).small⟩,hs⟩

end BeyondBox.CrossBoxes
