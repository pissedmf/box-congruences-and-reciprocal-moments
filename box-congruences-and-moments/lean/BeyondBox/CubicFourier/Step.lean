module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Arithmetic differencing on a finite window
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open scoped ComplexConjugate

variable {X : Type*} [AddCommGroup X]

/-- Product of the two translates, conjugating the second. -/
def corr (f : X → ℂ) (a b x : X) : ℂ :=
  f (x + a) * conj (f (x + b))

/-- A large enough summation window contains both the original and shifted supports. -/
def Room (S : Finset X) (w : X → ℂ) (t : X) : Prop :=
  ∀ x, w x ≠ 0 → x ∈ S ∧ x - t ∈ S

theorem sum_shift {S : Finset X} {w : X → ℂ} {t : X} (h : Room S w t) :
    (∑ x ∈ S, w (x + t)) = ∑ x ∈ S, w x := by
  classical
  rw [← sum_filter_of_ne (p := fun x => w (x + t) ≠ 0) (by simp),
      ← sum_filter_of_ne (s := S) (f := w) (p := fun x => w x ≠ 0) (by simp)]
  refine sum_bij' (fun x _ => x + t) (fun x _ => x - t) ?_ ?_ ?_ ?_ (by intros; rfl)
  · intro x hx
    have hx' := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨(h _ hx').1, hx'⟩
  · intro x hx
    have hx' := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨(h _ hx').2, by simpa using hx'⟩
  · simp
  · simp

theorem energy_le (S T : Finset X) (f : X → ℂ) :
    (∑ x ∈ S, ‖∑ a ∈ T, f (x + a)‖ ^ 2) ≤
      ∑ a ∈ T, ∑ b ∈ T, ‖∑ x ∈ S, corr f a b x‖ := by
  have e : ((∑ x ∈ S, ‖∑ a ∈ T, f (x + a)‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ T, ∑ b ∈ T, ∑ x ∈ S, corr f a b x := by
    rw [Complex.ofReal_sum, sum_comm (s := T) (t := T)]
    simp_rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  calc
    _ = ‖((∑ x ∈ S, ‖∑ a ∈ T, f (x + a)‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    _ ≤ _ := by
      rw [e]
      exact norm_sum_le_of_le T fun _ _ => norm_sum_le _ _

/-- The two-dimensional averaging step also works with arbitrary finite shift sets.
The cardinal of the shift set is squared, before any diagonal is discarded. -/
theorem step (S T : Finset X) (g f : X → ℂ) {B : ℝ}
    (hb : ∀ x, ‖g x‖ ≤ B) (period : ∀ t ∈ T, ∀ x, g (x + t) = g x)
    (space : ∀ t ∈ T, Room S f t) :
    ((#T : ℝ) * ‖∑ x ∈ S, g x * f x‖) ^ 2 ≤
      (#S : ℝ) * B ^ 2 * ∑ a ∈ T, ∑ b ∈ T, ‖∑ x ∈ S, corr f a b x‖ := by
  have avg : (#T : ℂ) * (∑ x ∈ S, g x * f x) =
      ∑ x ∈ S, g x * ∑ t ∈ T, f (x + t) := by
    simp_rw [mul_sum]
    rw [sum_comm (s := S) (t := T)]
    rw [← mul_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun t ht => ?_
    have h := sum_shift (S := S) (w := fun x => g x * f x) (t := t)
      (fun x hx => space t ht x fun hz => hx (by simp [hz]))
    simpa only [period t ht] using h.symm
  have c := sum_mul_sq_le_sq_mul_sq S (fun x => ‖g x‖) (fun x => ‖∑ t ∈ T, f (x + t)‖)
  rw [← Complex.norm_natCast, ← norm_mul, avg]
  calc
    _ ≤ (∑ x ∈ S, ‖g x * ∑ t ∈ T, f (x + t)‖) ^ 2 := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ (∑ x ∈ S, ‖g x‖ ^ 2) * ∑ x ∈ S, ‖∑ t ∈ T, f (x + t)‖ ^ 2 := by
      simpa only [norm_mul] using c
    _ ≤ _ := by
      refine mul_le_mul ?_ (energy_le S T f) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hb x) _

end BeyondBox.CubicFourier

namespace BeyondBox.CubicFourier

variable {X Y : Type*}

theorem sparse_sum (T : Finset X) (π : X → Y) (hinj : Set.InjOn π ↑T)
    (E : Finset Y) (e : ℕ) (he : #E ≤ e)
    (f : X → ℝ) {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G)
    (ht : ∀ v ∈ T, f v ≤ B) (hg : ∀ v ∈ T, π v ∉ E → f v ≤ G) :
    ∑ v ∈ T, f v ≤ (#T : ℝ) * G + e * B := by
  classical
  have hc : #(T.filter fun v => π v ∈ E) ≤ e := by
    refine le_trans (card_le_card_of_injOn π (t := E) ?_ ?_) he
    · exact fun _ hv => (mem_filter.mp hv).2
    · exact hinj.mono (by intro v hv; exact (mem_filter.mp hv).1)
  calc
    _ ≤ ∑ v ∈ T, (G + if π v ∈ E then B else 0) := by
      refine sum_le_sum fun v hv => ?_
      split_ifs with hx
      · exact (ht v hv).trans (le_add_of_nonneg_left hG)
      · simpa using hg v hv hx
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      gcongr

/-- The six inequalities distinguish all four corners of a translated parallelogram. -/
def Separated (a b c d : Y) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

variable [AddCommGroup X] [AddCommGroup Y]

def banned (a b u : Y) : Finset Y := {u, a + u - b, b + u - a}

theorem banned_card (a b u : Y) : #(banned a b u) ≤ 3 := by
  unfold banned
  exact (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))

theorem separated (π : X →+ Y) {a b u v : X} (h : π a ≠ π b)
    (hv : π v ∉ banned (π a) (π b) (π u)) :
    Separated (π (u + a)) (π (u + b)) (π (v + a)) (π (v + b)) := by
  simp only [banned, mem_insert, mem_singleton, not_or] at hv
  simp only [Separated, map_add]
  refine ⟨fun e => h (add_left_cancel e), fun e => hv.1 (add_right_cancel e).symm,
    ?_, ?_, fun e => hv.1 (add_right_cancel e).symm, fun e => h (add_left_cancel e)⟩
  · intro e
    exact hv.2.1 (eq_sub_iff_add_eq.mpr (by rw [← e, add_comm]))
  · intro e
    exact hv.2.2 (eq_sub_iff_add_eq.mpr (by rw [← e, add_comm]))

end BeyondBox.CubicFourier
