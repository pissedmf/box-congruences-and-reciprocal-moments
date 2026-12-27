module

public import BeyondBox.SparseSieve.Convergents

/-!
# Uniform arithmetic drift across the entire two-dimensional grid
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real Filter BeyondBox.Pairs.Endpoint.CF

structure Basis (α L : ℝ) (r b : ℚ) : Prop where
  link : Link α r b
  low : mag L 31 * reserve L ≤ r.den
  high : (b.den:ℝ) ≤ mag L 31.001
  err : |α*b.den - b.num| * b.den ≤ 1

variable {α L : ℝ} {r b : ℚ} {x : Point}

theorem first_basis (hi : ExponentTwo α) :
    ∀ᶠ L : ℝ in atTop, ∀ n, First α L n →
      Basis α L (α.convergent n) (α.convergent (n+1)) := by
  filter_upwards [first_band hi (by norm_num : (0:ℝ)<0.001) (by norm_num)] with L h
  intro n hn
  have e := adjacent hi.1 (n+1)
  refine ⟨adjacent hi.1 n,hn.1,by rw [show (31.001:ℝ)=31+0.001 by norm_num]; exact h n hn,?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e.grow) (abs_nonneg _))
    (link_error e)

theorem Basis.grow (h : Basis α L r b) : (r.den:ℝ) ≤ b.den :=
  Nat.cast_le.mpr h.link.grow

theorem Basis.q₀ (h : Basis α L r b) (hL : 0 ≤ L) : mag L 31 ≤ r.den := by
  have hr : 1 ≤ reserve L := one_le_exp_iff.mpr (by positivity)
  exact le_trans (le_mul_of_one_le_right (mag_pos _ _).le hr) h.low

theorem Basis.coprime (h : Basis α L r b) : r.den.Coprime b.den :=
  det_coprime (link_det h.link)

theorem Basis.drift (h : Basis α L r b) (x : Point) :
    |α * form r.den b.den x - numer r.num b.num x| * (mag L 31 * reserve L)^2 ≤
      form r.den b.den x := by
  let U := mag L 31 * reserve L
  have hU : 0 ≤ U := mul_nonneg (mag_pos _ _).le (reserve_pos _).le
  have aux (q : ℕ) (a : ℤ) (hq : U ≤ q) (he : |α*q-a| * q ≤ 1) :
      |α*q-a| * U^2 ≤ q := by
    have ha := pow_le_pow_left₀ hU hq 2
    exact (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans (by
      linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) q)])
  have h₀ := aux _ _ h.low ((mul_le_mul_of_nonneg_left h.grow
    (abs_nonneg _)).trans (link_error h.link))
  have h₁ := aux _ _ (h.low.trans h.grow) h.err
  have hh : α * form r.den b.den x - numer r.num b.num x =
      x.1*(α*r.den-r.num) + x.2*(α*b.den-b.num) := by
    rw [form,numer]
    push_cast
    ring
  rw [hh]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg _)) ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) x.1),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) x.2),add_mul,mul_assoc,mul_assoc (x.2:ℝ),form]
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))

def edgeWidth (L : ℝ) (q : ℕ) := (16:ℝ)*q / (mag L 22 * reserve L^2)

theorem Basis.phase_change (h : Basis α L r b) (x : Point) {j : ℤ}
    (hj : |(j:ℝ)| ≤ 4) {u v : ℕ}
    (hu : (u:ℝ) ≤ 2*mag L 20) (hv : (v:ℝ) ≤ 2*mag L 20) :
    |(j:ℝ)*α*(u*v:ℕ)*form r.den b.den x - (j*numer r.num b.num x:ℤ)*(u*v:ℕ)| ≤
      edgeWidth L (form r.den b.den x) := by
  let Q := form r.den b.den x
  let A := numer r.num b.num x
  have he : (j:ℝ)*α*(u*v:ℕ)*Q - (j*A:ℤ)*(u*v:ℕ) =
      (j:ℝ)*(u*v:ℕ)*(α*Q-A) := by push_cast; ring
  have hm := mag_pos L 20
  have hw : |(j:ℝ)*(u*v:ℕ)| ≤ 16 * mag L 20 ^ 2 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (u*v)),Nat.cast_mul]
    exact (mul_le_mul hj (mul_le_mul hu hv (by positivity) (by positivity))
      (by positivity) (by positivity)).trans_eq (by ring)
  have hb := mag_pos L 22
  have hc := reserve_pos L
  have he' : mag L 20 ^ 2 * mag L 22 = mag L 31 ^ 2 := by
    rw [mag_sq,mag_sq,mag_mul]
    norm_num
  rw [he,abs_mul,edgeWidth,le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw (abs_nonneg _)) (by positivity)) ?_
  have hr := h.drift x
  rw [mul_pow,← he'] at hr
  unfold Q A
  linarith

end BeyondBox.SparseSieve
