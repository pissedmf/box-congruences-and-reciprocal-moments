module

public import BeyondBox.CommonFrequency.Completion

/-!
# A maximal inequality on rectangular subintervals with arbitrary twists
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q Q : ℕ} [NeZero q] [NeZero Q] {α : Type*}

def energy (s : Finset α) (p : α → ZMod Q) (b : α → ℂ) (t : ZMod Q) : ℝ :=
  ‖∑ i ∈ s, b i * char (p i * t)‖ ^ 2

def collisions (s : Finset α) (p : α → ZMod Q) (w : α → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if p i = p j then w i else 0

omit [NeZero Q] in
theorem collisions_nn (s : Finset α) (p : α → ZMod Q) (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ collisions s p w :=
  sum_nonneg fun i _ => sum_nonneg fun _ _ => by split; exact hw i; exact le_rfl

/-- Taking absolute values only after the average is evaluated allows the
majorant to count collisions even in the presence of auxiliary phases. -/
theorem energy_sum (s : Finset α) (p : α → ZMod Q) (b : α → ℂ) (w : α → ℝ)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ w i) (hw : ∀ i ∈ s, w i ≤ 1) :
    ∑ t : ZMod Q, energy s p b t ≤ (Q : ℝ) * collisions s p w := by
  unfold energy collisions
  rw [common_frequency]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => sum_le_sum fun j hj => ?_)
    (Nat.cast_nonneg _)
  split
  · refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((hb j hj).trans (hw j hj))).trans (hb i hi)
  · exact le_rfl

def twist (x : α → ZMod q) (k : ZMod q) (b : α → ℂ) (i : α) : ℂ :=
  b i * char (-k * x i)

def restrict (x : α → ZMod q) (y : ZMod q) (n : ℕ) (b : α → ℂ) (i : α) : ℂ :=
  b i * hits (x i) n y

@[simp] theorem norm_twist (x : α → ZMod q) (k : ZMod q) (b : α → ℂ) (i : α) :
    ‖twist x k b i‖ = ‖b i‖ := by rw [twist,norm_mul,unit,mul_one]

def envelope (x : α → ZMod q) (B : (α → ℂ) → ℝ) (b : α → ℂ) : ℝ :=
  fee q * ∑ k : ZMod q, tariff k * B (twist x k b)

theorem lift_bound (x : α → ZMod q) {B C : (α → ℂ) → ℝ}
    (h : ∀ b, B b ≤ C b) (b : α → ℂ) : envelope x B b ≤ envelope x C b :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (h _) (tariff_nonneg k)) (fee_nn _)

theorem envelope_sum (x : α → ZMod q) {T : Type*} [Fintype T]
    (B : T → (α → ℂ) → ℝ) (b : α → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ k, ∑ t : T, B t (twist x k b) ≤ C) :
    ∑ t : T, envelope x (B t) b ≤ fee q ^ 2 * C := by
  unfold envelope
  rw [← mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (fee_nn _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (tariff_total q) hC)
  rw [sum_mul]
  exact sum_le_sum fun k _ => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h k) (tariff_nonneg _)

theorem restrict_energy (s : Finset α) (p : α → ZMod Q) (t : ZMod Q)
    (x : α → ZMod q) (y : ZMod q) {n : ℕ} (hn : n ≤ q) (b : α → ℂ) :
    energy s p (restrict x y n b) t ≤ envelope x (fun b' => energy s p b' t) b := by
  refine le_trans (le_of_eq ?_) (completion_bound hn y fun k =>
    ∑ i ∈ s, twist x k b i * char (p i * t))
  unfold energy
  simp only [restrict,completed_hits,mul_sum,sum_mul,twist]
  rw [sum_comm]
  congr 2
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

variable (s : Finset α) (p : α → ZMod Q) (x y : α → ZMod q) (b : α → ℂ)

def maximal (t : ZMod Q) : ℝ :=
  envelope x (envelope y (fun b' => energy s p b' t)) b

theorem maximal_nn (t : ZMod Q) : 0 ≤ maximal s p x y b t := by
  unfold maximal envelope energy
  exact mul_nonneg (fee_nn _) (sum_nonneg fun _ _ => mul_nonneg (tariff_nonneg _)
    (mul_nonneg (fee_nn _) (sum_nonneg fun _ _ => mul_nonneg (tariff_nonneg _) (sq_nonneg _))))

theorem maximal_dominates (t : ZMod Q) (a c : ZMod q) {n m : ℕ} (hn : n ≤ q) (hm : m ≤ q) :
    energy s p (restrict y c m (restrict x a n b)) t ≤ maximal s p x y b t := by
  have h : restrict y c m (restrict x a n b) = restrict x a n (restrict y c m b) := by
    ext i
    simp only [restrict]
    ring
  rw [h]
  have ht (k) : twist x k (restrict y c m b) = restrict y c m (twist x k b) := by
    ext i
    simp only [restrict,twist]
    ring
  refine (restrict_energy s p t x a hn _).trans ?_
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (by rw [ht]; exact restrict_energy s p t y c hm _)
      (tariff_nonneg k)) (fee_nn q)

theorem maximal_sum (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hle : ∀ i ∈ s, w i ≤ 1)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ w i) :
    ∑ t : ZMod Q, maximal s p x y b t ≤ fee q ^ 4 * (Q * collisions s p w) := by
  have hc := mul_nonneg (Nat.cast_nonneg (α := ℝ) Q) (collisions_nn s p w hw)
  rw [show 4 = 2+2 by rfl,pow_add,mul_assoc]
  refine envelope_sum x (fun t => envelope y (fun b' => energy s p b' t)) b
    (mul_nonneg (sq_nonneg _) hc) fun k => ?_
  refine envelope_sum y (fun t b' => energy s p b' t) _ hc fun l =>
    energy_sum _ _ _ _ ?_ hle
  simpa only [norm_twist] using hb

end BeyondBox.CommonFrequency
