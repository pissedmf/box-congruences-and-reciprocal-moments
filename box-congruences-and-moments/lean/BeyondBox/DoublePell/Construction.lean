module

public import BeyondBox.DoublePell.Factors
public import BeyondBox.DoublePell.Unit

/-!
# The two simultaneous factorizations at a prescribed pair of exponents
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

variable {d A K h m l N : ℕ} {α : ℝ} {a z : ℤ√(d : ℤ)}

theorem Choice.numerator (c : Choice A K a z) (hd : 0 < d) (hs : ¬ IsSquare d)
    (hm : 0 < m) (hb : Balanced h) (he : h = 2*l+1) :
    Split (posEmb z ^ ((m+1)*(h+1))) ((a*z^(2*m))^h).im ∧ ((a*z^(2*m))^h).im ≠ 0 := by
  obtain ⟨hxy,hu⟩ := c.dominate (show 0 < 2*m by omega)
  have hy : negEmb (a*z^(2*m)) ≠ 0 := by
    intro h0
    have h' := negEmb_injective hs (h0.trans (map_zero negEmb).symm)
    rw [h',map_zero,map_zero,abs_zero] at hxy
    exact lt_irrefl _ hxy
  have hp := balanced_split hd hy hxy (one_le_pow₀ c.gt.le) hu hb he
  rw [← pow_mul,show (2*m+2)*(l+1)=(m+1)*(h+1) by rw [he]; ring] at hp
  exact ⟨hp,im_pow_ne_zero hxy (by omega)⟩

theorem Choice.denominator (c : Choice A K a z) (hd : 0 < d) (he : h = 2*l+1) (m : ℕ) :
    Split (posEmb z ^ ((m+1)*(h+1))) ((A : ℤ)*((a^l*z^(m*h))^2).im) := by
  have hz := c.pos
  have hv : |posEmb (a^l*z^(m*h))| ≤ posEmb z^(l+m*h) := by
    rw [map_mul,map_pow,map_pow,abs_mul,abs_pow,abs_pow,abs_of_pos hz,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) c.posControl _) (by positivity)
  have hv' : |negEmb (a^l*z^(m*h))| ≤ posEmb z^(l+m*h) := by
    rw [map_mul,map_pow,map_pow,c.inv,abs_mul,abs_pow,abs_pow,abs_inv,abs_of_pos hz,pow_add]
    have hi : (posEmb z)⁻¹ ≤ posEmb z := (inv_le_one_of_one_le₀ c.gt.le).trans c.gt.le
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) c.negControl _)
      (pow_le_pow_left₀ (by positivity) hi _) (by positivity) (by positivity)
  let v := a^l*z^(m*h)
  obtain ⟨hr,hi⟩ := coords_le hd hv hv'
  have hbig : l + m*h + 1 ≤ (m+1)*(h+1) := by rw [he]; nlinarith
  refine ⟨2*(A : ℤ)*v.re,v.im,?_,hi.trans (pow_le_pow_right₀ c.gt.le (by omega)),?_⟩
  · push_cast
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*A)]
    apply (mul_le_mul c.denom hr (abs_nonneg _) hz.le).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ c.gt.le hbig
  · change 2*(A:ℤ)*v.re*v.im = A*(v^2).im
    rw [im_sq]
    ring

theorem Choice.error (c : Choice A K a z) (ha : posEmb a = (A : ℝ)*α)
    (he : h = 2*l+1) (m : ℕ) :
    |(((a*z^(2*m))^h).im : ℝ) - α * ((A : ℤ)*((a^l*z^(m*h))^2).im : ℤ)| ≤
      posEmb z^h / posEmb z^(2*m*h) := by
  let v := a^l*z^(m*h)
  have hz := c.pos
  have eq : (a*z^(2*m))^h = a * v^2 := by
    unfold v
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← mul_assoc,← pow_succ']
    rw [show m*h*2=2*m*h by ring,show l*2+1=h by omega]
  have et := twist a (v^2)
  rw [ha] at et
  rw [eq,Int.cast_mul,Int.cast_natCast]
  change |((a*v^2).im : ℝ) - α * (A*((v^2).im : ℝ))| ≤ _
  rw [show α * (A*((v^2).im : ℝ)) = (A*α)*((v^2).im : ℝ) by ring,et]
  unfold v
  rw [map_pow,map_mul,map_pow,map_pow,c.inv,abs_mul,abs_pow,abs_mul,
    abs_pow,abs_pow,abs_inv,abs_of_pos hz,mul_pow,← pow_mul,← pow_mul,
    ← mul_assoc,inv_pow,← div_eq_mul_inv,show m*h*2=2*m*h by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show h=l*2+1 by omega,pow_succ']
  exact mul_le_mul c.coeff (pow_le_pow_left₀ (abs_nonneg _) c.negControl _)
    (by positivity) hz.le

theorem Choice.gap (c : Choice A K a z) (hd : 0 < d) (hs : ¬ IsSquare d)
    (ha : posEmb a = (A : ℝ)*α)
    (hg : ∀ {T : ℝ} {N : ℕ} {p q : ℤ}, 1 ≤ T → (K : ℝ) * T^2 ≤ N →
      Split T p → Split T q → p ≠ 0 → δ α N ≤ 8 * |(p : ℝ) - α * q|)
    (hm : 0 < m) (hb : Balanced h) (he : h = 2*l+1)
    (hN : posEmb z ^ (2*(m+1)*(h+1)+1) ≤ N) :
    δ α N ≤ posEmb z^(h+1) / posEmb z^(2*m*h) := by
  have hz := c.pos
  obtain ⟨hp,hn⟩ := c.numerator hd hs hm hb he
  have hq := c.denominator hd he m
  have hk : K * (posEmb z ^ ((m+1)*(h+1)))^2 ≤ N := by
    rw [← pow_mul, show (m+1)*(h+1)*2 = 2*(m+1)*(h+1) by ring]
    apply (mul_le_mul_of_nonneg_right c.rank (by positivity)).trans
    rw [← pow_succ']
    exact hN
  apply (hg (one_le_pow₀ c.gt.le) hk hp hq hn).trans
  apply (mul_le_mul c.eight (c.error ha he m) (abs_nonneg _) hz.le).trans_eq
  rw [← mul_div_assoc,← pow_succ']

end BeyondBox.DoublePell
