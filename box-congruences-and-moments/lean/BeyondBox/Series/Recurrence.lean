module

public import BeyondBox.Series.Powers

/-!
# Formal integral fractions of bounded series are bounded
-/

@[expose] public section

noncomputable section

open Finset PowerSeries BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Series

variable {F : Type*} [Field F] {D : Scale F} {x y B : F⟦X⟧} {a b c q r : ℝ}

theorem High.lower (h : High D x q) (hl : b ≤ q) : High D x b :=
  D.series.lower h hl

theorem High.mul (h : High D x a) (g : High D y b) : High D (x*y) (a+b) :=
  D.series.mul h g

theorem High.pow (n : ℕ) (h : High D x a) : High D (x^n) (n*a) :=
  D.series.pow n h

variable {f : F⟦X⟧} {d : ℕ}

theorem initial (hf : High D f a) (hx : High D (f*x) a)
    (n : ℕ) (hn : n ≤ d) : High D (f^d*x^n) (d*a) := by
  have he := (hf.pow (d-n)).mul (hx.pow n)
  rw [mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel hn] at he
  exact he.lower (by rw [Nat.cast_sub hn]; linarith)

theorem recurrence (hf : High D f a) (hx : High D (f*x) a)
    (u : ℕ → F⟦X⟧) (hu : ∀ j < d, High D (u j) q) (hq : q ≤ 0)
    (he : x^d = ∑ j ∈ range d, u j*x^j) :
    Powers D (f^d) x (d*a) q := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n d with hn|hn
    · exact (initial hf hx _ hn).lower
        (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) hq))
    let k := n-d
    have hk : n = d+k := (Nat.add_sub_of_le hn.le).symm
    rw [show x^n=x^d*x^k by rw [← pow_add,← hk],he,sum_mul,mul_sum]
    apply D.series.sum
    intro i hi
    rw [mem_range] at hi
    have h := (ih (i+k) (by omega)).mul (hu i hi)
    rw [show f^d * (u i*x^i*x^k) = f^d*x^(i+k)*u i by ring]
    have hv := mul_le_mul_of_nonpos_right
      (show ((i+k:ℕ):ℝ)+1 ≤ n by exact_mod_cast (by omega : i+k+1 ≤ n)) hq
    exact h.lower (by linarith)

def RealOrders (D : Scale F) : Prop := ∀ x : F, x ≠ 0 → ∃ s, D.Exact x s

def Bdd (D : Scale F) (x : F⟦X⟧) := ∃ b, High D x b

theorem common (u : ℕ → F⟦X⟧) (h : ∀ i < d, Bdd D (u i)) :
    ∃ b : ℝ, b ≤ 0 ∧ ∀ i < d, High D (u i) b := by
  induction d with
  | zero => exact ⟨0,le_rfl,fun i hi => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨b,hb,hb'⟩ := ih fun i hi => h i (by omega)
    obtain ⟨c,hc⟩ := h n (by omega)
    refine ⟨min b c,(min_le_left _ _).trans hb,fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
    · exact (hb' i hl).lower (min_le_left _ _)
    exact hc.lower (min_le_right _ _)

theorem integral (hD : RealOrders D) (hf : Bdd D f) (hx : Bdd D (f*x))
    (hn : constantCoeff f ≠ 0) (u : ℕ → F⟦X⟧)
    (hu : ∀ j < d, Bdd D (u j)) (he : x^d = ∑ j ∈ range d, u j*x^j) :
    Bdd D x := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hx
  obtain ⟨c,hc⟩ := hD _ hn
  obtain ⟨q,hq,hu'⟩ := common u hu
  have hp := recurrence (ha.lower (min_le_left a b)) (hb.lower (min_le_right a b))
    u hu' hq he
  refine ⟨q,hp.bounded (c := d*c) ?_⟩
  rw [map_pow]
  exact hc.pow d

end BeyondBox.Series
