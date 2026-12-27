module

public import BeyondBox.MovingSupports.Draws
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# Second moment of a random sum of rank-one projectors
-/

@[expose] public section


noncomputable section

open Finset
open scoped Classical BigOperators

namespace BeyondBox.MovingSupports

variable {J A W : Type} [Fintype J] [Fintype A] [Fintype W]

def pair (x y : J → ℝ) := ∑ j, x j * y j

def projector (x : J → ℝ) (i : J × J) := x i.1 * x i.2

theorem pair_projector (x y : J → ℝ) :
    pair (projector x) (projector y) = pair x y ^ 2 := by
  simp only [pair, projector, Fintype.sum_prod_type, sq, sum_mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

theorem pair_bound (x y : J → ℝ) :
    pair x y ^ 2 ≤ pair x x * pair y y := by
  simp only [pair, ← sq]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem pair_comm (x y : J → ℝ) : pair x y = pair y x :=
  sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem pair_expansion (x : J → ℝ) (f : A → ℝ) (v : A → J → ℝ) :
    pair x (fun j ↦ ∑ i, f i * v i j) = ∑ i, f i * pair x (v i) := by
  unfold pair
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

def fluctuation (f : A → W → ℝ) (u : A → J → ℝ) (w : W) (j : J × J) :=
  ∑ x, f x w * projector (u x) j

omit [Fintype W] in
theorem pair_fluctuation (f : A → W → ℝ) (u : A → J → ℝ) (w : W) (z : J → ℝ) :
    pair (fluctuation f u w) (projector z) =
      ∑ x, f x w * pair (u x) z ^ 2 := by
  rw [pair_comm]
  refine (pair_expansion _ (fun x ↦ f x w) (fun x ↦ projector (u x))).trans ?_
  exact sum_congr rfl fun x _ ↦ by rw [pair_comm (projector z), pair_projector]

omit [Fintype W] in
theorem square_fluctuation (f : A → W → ℝ) (u : A → J → ℝ) (w : W) :
    pair (fluctuation f u w) (fluctuation f u w) =
      ∑ x, ∑ y, f x w * f y w * pair (u y) (u x) ^ 2 := by
  calc
    _ = ∑ x, f x w * pair (fluctuation f u w) (projector (u x)) :=
      pair_expansion _ (fun x ↦ f x w) (fun x ↦ projector (u x))
    _ = _ := by simp_rw [pair_fluctuation, mul_sum, mul_assoc]

theorem average_fluctuation (f : A → W → ℝ) (u : A → J → ℝ) :
    (𝔼 w, pair (fluctuation f u w) (fluctuation f u w)) =
      ∑ x, ∑ y, (𝔼 w, f x w * f y w) * pair (u y) (u x) ^ 2 := by
  simp_rw [square_fluctuation, expect_sum_comm, expect_mul]

/-- Off-class covariance vanishes. Within a class only an upper bound
is needed, so it suffices to know all projectors have trace one. -/
theorem average_fluctuation_le (f : A → W → ℝ) (u : A → J → ℝ)
    (hu : ∀ x, pair (u x) (u x) = 1)
    (same : A → A → Prop) {M d : ℝ} (hd : 0 ≤ d)
    (ho : ∀ x y, ¬same x y → (𝔼 w, f x w * f y w) = 0)
    (hh : ∀ x y, same x y → (𝔼 w, f x w * f y w) ≤ d)
    (hm : ∀ x, ((univ.filter (same x)).card : ℝ) ≤ M) :
    (𝔼 w, pair (fluctuation f u w) (fluctuation f u w)) ≤ Fintype.card A * (M*d) := by
  rw [average_fluctuation]
  calc
    _ ≤ ∑ _x : A, M*d := by
      refine sum_le_sum fun x _ ↦ ?_
      calc
        _ ≤ ∑ y, bit (same x y) * d := by
          refine sum_le_sum fun y _ ↦ ?_
          by_cases h : same x y
          · rw [bit_of h, one_mul]
            exact (mul_le_mul_of_nonneg_right (hh x y h) (sq_nonneg _)).trans
              (mul_le_of_le_one_right hd (by simpa [hu] using pair_bound (u y) (u x)))
          rw [ho _ _ h,bit_of_not h,zero_mul,zero_mul]
        _ ≤ _ := by rw [← sum_mul,bit_sum]; exact mul_le_mul_of_nonneg_right (hm x) hd
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

end BeyondBox.MovingSupports

end

/-!
## Discarding nontransverse incidences while retaining the span
-/


noncomputable section

open Finset
open scoped Classical BigOperators

namespace BeyondBox.MovingSupports

variable {J A W : Type} [Fintype J] [Fintype A] [Fintype W]

def lost (hit keep : W → A → Prop) (w : W) :=
  ∑ x, bit (hit w x ∧ ¬ keep w x)

def centered (hit : W → A → Prop) (d : ℝ) (x : A) (w : W) := bit (hit w x) - d

omit [Fintype W] in
/-- A small fluctuation and few deletions imply a nonzero evaluation
for every unit direction whose expected quadratic mass is large enough. -/
theorem retains (hit keep : W → A → Prop) (u : A → J → ℝ)
    (hu : ∀ x, pair (u x) (u x) = 1) (w : W) {t d : ℝ}
    (hb : lost hit keep w < t)
    (hv : pair (fluctuation (centered hit d) u w) (fluctuation (centered hit d) u w) < t^2)
    (z : J → ℝ) (hz : pair z z = 1) (hm : 2*t ≤ d * ∑ x, pair (u x) z ^ 2) :
    ∃ x, hit w x ∧ keep w x ∧ pair (u x) z ≠ 0 := by
  by_contra hn
  have hs : ∑ x, bit (hit w x) * pair (u x) z ^ 2 ≤ lost hit keep w := by
    refine sum_le_sum fun x _ ↦ ?_
    by_cases hx : hit w x
    · rw [bit_of hx,one_mul]
      by_cases hk : keep w x
      · have he : pair (u x) z = 0 := Classical.byContradiction fun h ↦ hn ⟨x,hx,hk,h⟩
        rw [he,zero_pow (by decide : 2 ≠ 0)]
        exact bit_nn _
      rw [bit_of (And.intro hx hk)]
      simpa [hu,hz] using pair_bound (u x) z
    rw [bit_of_not hx, zero_mul]
    exact bit_nn _
  let M := fluctuation (centered hit d) u w
  have hh : pair M (projector z) < -t := by
    unfold M
    rw [pair_fluctuation]
    simp_rw [centered,sub_mul]
    rw [sum_sub_distrib,← mul_sum]
    linarith
  have ht : 0 ≤ lost hit keep w := sum_nonneg fun _ _ ↦ bit_nn _
  have hsq := pair_bound M (projector z)
  rw [pair_projector,hz,one_pow,mul_one] at hsq
  have hl : t ^ 2 < pair M (projector z) ^ 2 := by nlinarith
  exact hv.not_ge (hl.le.trans hsq)

/-- One first-moment estimate for the sum of the squared fluctuation
and a weighted deletion cost handles both required events. -/
theorem select_equation [Nonempty W] (hit keep : W → A → Prop) (u : A → J → ℝ)
    (hu : ∀ x, pair (u x) (u x) = 1) {t d M : ℝ} (ht : 0 < t) (hd : 0 ≤ d)
    (same : A → A → Prop)
    (ho : ∀ x y, ¬same x y →
      (𝔼 w, centered hit d x w * centered hit d y w) = 0)
    (hh : ∀ x y, same x y →
      (𝔼 w, centered hit d x w * centered hit d y w) ≤ d)
    (hm : ∀ x, ((univ.filter (same x)).card : ℝ) ≤ M)
    (hb : ∀ x, (𝔼 w, bit (hit w x ∧ ¬ keep w x)) ≤ d^2)
    (hcost : Fintype.card A * (M*d) + t * (Fintype.card A * d^2) < t^2) :
    ∃ w, lost hit keep w < t ∧ ∀ z : J → ℝ, pair z z = 1 →
      2*t ≤ d * ∑ x, pair (u x) z ^ 2 → ∃ x, hit w x ∧ keep w x ∧ pair (u x) z ≠ 0 := by
  let F w := fluctuation (centered hit d) u w
  have he : (𝔼 w, lost hit keep w) ≤ Fintype.card A * d^2 := by
    unfold lost
    rw [expect_sum_comm]
    exact (sum_le_sum (fun x _ ↦ hb x)).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])
  have hs : (𝔼 w, (pair (F w) (F w) + t * lost hit keep w)) < t^2 := by
    rw [expect_add_distrib,← mul_expect]
    exact lt_of_le_of_lt (add_le_add
      (average_fluctuation_le _ _ hu same hd ho hh hm) (mul_le_mul_of_nonneg_left he ht.le)) hcost
  have hw : ∃ w, pair (F w) (F w) + t * lost hit keep w < t^2 := by
    by_contra! h
    exact hs.not_ge ((Fintype.expect_const (ι := W) (t^2)).symm.le.trans
      (expect_le_expect fun w _ ↦ h w))
  obtain ⟨w,hw⟩ := hw
  have hn : 0 ≤ pair (F w) (F w) := sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hl : 0 ≤ lost hit keep w := sum_nonneg fun _ _ ↦ bit_nn _
  have hb' : lost hit keep w < t := by
    apply lt_of_mul_lt_mul_left _ ht.le
    nlinarith
  have hv : pair (F w) (F w) < t^2 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg ht.le hl)) hw
  exact ⟨w,hb',retains _ _ _ hu _ hb' hv⟩

end BeyondBox.MovingSupports

end
