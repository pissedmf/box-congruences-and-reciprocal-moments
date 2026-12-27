module

public import BeyondBox.CommonFrequency.Fourier
public import BeyondBox.CommonFrequency.Rows

/-!
# Reduction of complete periods and squared error on one stratum
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q Q : ℕ} [NeZero q] [NeZero Q]

theorem full_period {M : Type*} [AddCommMonoid M] (hd : Q ∣ q)
    (f : ZMod Q → M) :
    (∑ y : ZMod q, f y.val) = (q / Q) • ∑ x : ZMod Q, f x := by
  rw [sum_range,sum_range]
  have he (n : ℕ) : ∑ y ∈ range (n*Q), f y = n • ∑ x ∈ range Q, f x := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [Nat.succ_mul,sum_range_add,hn,add_smul,one_smul]
      simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add]
  trans ∑ i ∈ range q, f i
  · exact sum_congr rfl fun i hi => congrArg (fun t : ℕ => f t)
      (ZMod.val_natCast_of_lt (mem_range.mp hi))
  have hp := he (q/Q)
  rwa [Nat.div_mul_cancel hd] at hp

def occupancy (s : Finset (ℕ × ℕ)) (z : ℕ) (b y : ZMod Q) : ℝ :=
  (s.filter fun p => y = b * point Q z p).card

def mass (s : Finset (ℕ × ℕ)) (Q L : ℕ) : ℝ := (s.card : ℝ) * L / Q

def sound (s : Finset (ℕ × ℕ)) (z : ℕ) (b k : ZMod Q) : ℂ :=
  ∑ p ∈ s, char (-k * (b * point Q z p))

omit [NeZero Q] in
theorem occupancy_cast (s : Finset (ℕ × ℕ)) (z L : ℕ) (b y : ZMod Q) :
    (window (occupancy s z b) L y : ℂ) =
    weighted s ({()} : Finset Unit) (fun _ => 1) (fun p _ => b * point Q z p) L y := by
  simp only [window,occupancy,weighted,sum_singleton,one_mul,hits]
  push_cast
  simp only [← sum_boole]
  rw [sum_comm]

omit [NeZero Q] in
theorem window_period (hd : Q ∣ q) (w : ZMod Q → ℝ) (L : ℕ) (y : ZMod q) :
    window (fun v : ZMod q => w v.val) L y = window w L y.val := by
  refine sum_congr rfl fun i _ => congrArg w ?_
  have h := congrArg (ZMod.castHom hd (ZMod Q))
    (ZMod.natCast_zmod_val (y + (i : ZMod q)))
  rw [map_natCast,map_add,map_natCast] at h
  rw [h,ZMod.castHom_apply,ZMod.cast_eq_val]

theorem class_energy (s : Finset (ℕ × ℕ)) (z L : ℕ) (b : ZMod Q) :
    variance (occupancy s z b) ((s.card : ℝ) / Q) L =
      (∑ k ∈ univ.erase (0 : ZMod Q), ‖progression k L‖ ^ 2 * ‖sound s z b k‖ ^ 2)
        / (Q : ℝ) ^ 2 := by
  have h := weighted_parseval s ({()} : Finset Unit) (fun _ => 1)
    (fun p _ => b * point Q z p) L
  simp only [← occupancy_cast,center,sum_const,nsmul_eq_mul,mul_one,card_singleton,
    Nat.cast_one,amplitude,one_mul] at h
  refine Eq.trans ?_ h
  unfold variance
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [← sq_abs,← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  ring_nf

theorem period_variance (hd : Q ∣ q) (w : ZMod Q → ℝ) (m : ℝ) (L : ℕ) :
    variance (fun v : ZMod q => w v.val) m L = variance w m L := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  simp only [variance,window_period hd]
  rw [full_period hd (fun y => (window w L y - m * L)^2),nsmul_eq_mul,
    Nat.cast_div hd hQ.ne']
  field_simp

end BeyondBox.CommonFrequency
