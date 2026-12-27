module

public import BeyondBox.TwistLogTest.Line

/-!
# From the quartic determinant estimate to a uniform power bound
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest

/-- Vanishing of the four partial derivatives forces the zero vector. -/
def smoothSplit (m n : ℕ) : Prop :=
  ∀ a b c d : ℂ, (n:ℂ)^2 * (b * (3*a^2-b^2)) = 0 →
    (n:ℂ)^2 * (a * (a^2-3*b^2)) = 0 →
    (m:ℂ)^2 * (d * (3*c^2-d^2)) = 0 →
    (m:ℂ)^2 * (c * (c^2-3*d^2)) = 0 →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0

private lemma partials {a b : ℂ} {n : ℕ} (hn : 0 < n)
    (h1 : (n:ℂ)^2 * (b * (3*a^2-b^2)) = 0)
    (h2 : (n:ℂ)^2 * (a * (a^2-3*b^2)) = 0) : a = 0 ∧ b = 0 := by
  have hn' : (n:ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn.ne')
  have hb := (mul_eq_zero.mp h1).resolve_left hn'
  have ha := (mul_eq_zero.mp h2).resolve_left hn'
  by_cases ha0 : a = 0
  · simp [ha0] at hb
    exact ⟨ha0,hb⟩
  by_cases hb0 : b = 0
  · simp [hb0,ha0] at ha
  have he1 := sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hb0)
  have he2 := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left ha0)
  have hd : (8:ℂ)*a^2 = 0 := by
    calc
      _ = 3*(3*a^2)-a^2 := by ring
      _ = 0 := by rw [he1,← he2,sub_self]
  exact (mul_ne_zero (by norm_num : (8:ℂ) ≠ 0) (pow_ne_zero _ ha0) hd).elim

theorem smooth_split {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : smoothSplit m n := by
  intro a b c d ha hb hc hd
  obtain ⟨ha',hb'⟩ := partials hn ha hb
  exact ⟨ha',hb',partials hm hc hd⟩

/-- The uniform estimate off the geometric lines, in the positive chart
of the split quartic. The coprime pairs are primitive representatives,
so their projective height is the maximum of the two numerators. -/
def SalbergerQuartic (K : ℝ) : Prop :=
  ∀ (T m n : ℕ), 1 < T → 0 < m → 0 < n → smoothSplit m n → ∀ S : Finset ((ℕ × ℕ) × (ℕ × ℕ)),
    (∀ z ∈ S, 0 < z.1.2 ∧ z.1.2 < z.1.1 ∧ z.1.1 ≤ T ∧ z.1.1.Coprime z.1.2 ∧
      0 < z.2.2 ∧ z.2.2 < z.2.1 ∧ z.2.1 ≤ T ∧ z.2.1.Coprime z.2.2 ∧
      (n:ℂ)^2 * binary z.1.1 z.1.2 = (m:ℂ)^2 * binary z.2.1 z.2.2 ∧
      ¬onLine z.1.1 z.1.2 z.2.1 z.2.2 m n) →
    (S.card:ℝ) ≤ K * (Real.sqrt T ^ 3 * Real.log T ^ 4 + T)

private lemma log_fourth {x : ℝ} (hx : 1 < x) :
    Real.log (x^4)^4 ≤ 16^4*x := by
  let y := Real.sqrt (Real.sqrt x)
  have hx' : 0 < x := zero_lt_one.trans hx
  have hy : 0 < y := by unfold y; positivity
  have he : y^4 = x := by
    unfold y
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hx'.le]
  have hu : Real.log (x^4) ≤ 16*y := by
    rw [← he,Real.log_pow,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos hy]
  have hl : 0 ≤ Real.log (x^4) := Real.log_nonneg (one_le_pow₀ hx.le)
  exact (pow_le_pow_left₀ hl hu 4).trans_eq (by rw [mul_pow,he])

lemma quartic_cost {B : ℕ} (hb : 1 < B) :
    Real.sqrt (↑(B^4) : ℝ)^3 * Real.log (↑(B^4) : ℝ)^4 + ↑(B^4) ≤
      (16^4+1)*(B:ℝ)^7 := by
  push_cast
  have hb' : (1:ℝ) < B := by exact_mod_cast hb
  have hh : Real.sqrt ((B:ℝ)^4) = (B:ℝ)^2 := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sqrt_sq (sq_nonneg _)]
  rw [hh]
  have hs : (B:ℝ)^4 ≤ (B:ℝ)^7 :=
    pow_le_pow_right₀ hb'.le (by decide)
  exact (add_le_add (mul_le_mul_of_nonneg_left (log_fourth hb') (by positivity)) hs).trans_eq
    (by ring)

theorem quartic_count {K : ℝ} (hK : 0 < K) (hS : SalbergerQuartic K)
    {B m n : ℕ} (hb : 0 < B) (hm : 0 < m) (hn : 0 < n)
    (S : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (h : ∀ z ∈ S, 0 < z.1.2 ∧ z.1.2 < z.1.1 ∧ z.1.1 ≤ B^4 ∧ z.1.1.Coprime z.1.2 ∧
      0 < z.2.2 ∧ z.2.2 < z.2.1 ∧ z.2.1 ≤ B^4 ∧ z.2.1.Coprime z.2.2 ∧
      (n:ℂ)^2 * binary z.1.1 z.1.2 = (m:ℂ)^2 * binary z.2.1 z.2.2 ∧
      z.1.1 * z.2.2 ≠ z.2.1 * z.1.2 ∧
      (z.1.1+z.1.2)*z.2.2 ≠ (z.1.1-z.1.2)*z.2.1) :
    S.card ≤ ⌈K*(16^4+1)⌉₊ * B^7 := by
  rcases S.eq_empty_or_nonempty with h0 | ⟨w,hw⟩
  · simp [h0]
  obtain ⟨h1,h2,h3,_⟩ := h w hw
  have h4 : 1 < B^4 := by omega
  have hb1 : 1 < B := by
    by_contra! ht
    have hB : B = 1 := by omega
    simp [hB] at h4
  have hs : (S.card : ℝ) ≤ K * (Real.sqrt (↑(B^4) : ℝ)^3 *
      Real.log (↑(B^4) : ℝ)^4 + ↑(B^4)) := by
    refine hS _ _ _ h4 hm hn (smooth_split hm hn) S fun z hz => ?_
    obtain ⟨h1',h2',h3',h4',h5',h6',h7',h8',he,ha,hb'⟩ := h z hz
    refine ⟨h1',h2',h3',h4',h5',h6',h7',h8',he,?_⟩
    intro hline
    exact (line_cross h1' h2' h5' h6' hn he hline).elim ha hb'
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_pow]
  refine hs.trans ((mul_le_mul_of_nonneg_left (quartic_cost hb1) hK.le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

end BeyondBox.TwistLogTest
