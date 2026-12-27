module

public import BeyondBox.CommonFrequency.Average

/-!
# Exceptional sets, explicit cubic persistence and a covering argument
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q H K r z a : ℕ} {D B : ℝ} [NeZero q]

theorem good (ha : a < q) (hc : a.Coprime q) (hg : a ∉ flagged q z H r K B)
    {x : Choice} (hx : x.valid H r K) : V q z a x ≤ B := by
  by_contra! h
  exact hg (mem_filter.mpr ⟨mem_range.mpr ha,hc,x,hx,h⟩)

theorem flagged_size (hd : Loss q D) (hr : 0 < r) (hrK : r ≤ K)
    (hK : K ≤ H) (hH : H ≤ q) (hk : H*K ≤ q) (hscale : (H : ℝ)^2 * K ≤ D*q*r^2)
    (z : ℕ) (B : ℝ) :
    ((flagged q z H r K B).card : ℝ) * B ≤ 88 * D^10 * q := by
  let A := flagged q z H r K B
  have ha : Reduced q A := by
    intro a h
    obtain ⟨hr,hc,_⟩ := mem_filter.mp h
    exact ⟨mem_range.mp hr,hc⟩
  have hp (a : ℕ) : ∃ x : Choice, a ∈ A → x.valid H r K ∧ B < V q z a x := by
    by_cases h : a ∈ A
    · obtain ⟨x,hx⟩ := (mem_filter.mp h).2.2
      exact ⟨x,fun _ => hx⟩
    exact ⟨⟨0,0,0,0⟩,fun h' => (h h').elim⟩
  choose x hx using hp
  refine le_trans ?_ (unconditional hd hr hrK hK hH hk hscale ha z x
    (fun a h => (hx a h).1))
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s := A) fun a h => (hx a h).2.le

theorem persistence_upper {W : ZMod q → ℝ} {m w E : ℝ} {L : ℕ}
    (hW : ∀ y, 0 ≤ W y) (hm : 0 ≤ m) (hL : L ≤ H)
    (hV : ∀ j ≤ 2*H, variance W m j ≤ B)
    (y : ZMod q) (hw : 0 ≤ w) (hwq : w < q) (hwH : w ≤ H)
    (he : m*w < E) (hb : (q:ℝ)*B < w*(E-m*w)^2) :
    |window W L y - m*L| < E := by
  by_contra! h
  obtain ⟨j,hj,h'⟩ := persistence hW hm hL y hw hwq hwH he h
  exact (not_le_of_gt hb) (h'.trans (mul_le_mul_of_nonneg_left (hV j hj) (Nat.cast_nonneg _)))

theorem discrepancy_test {x : Choice} (hx : x.valid (2*H) r K) (hxL : x.L ≤ H)
    (ha : a < q) (hc : a.Coprime q) (hg : a ∉ flagged q z (2*H) r K B)
    (y : ZMod q) {w E : ℝ} (hw : 0 ≤ w) (hwq : w < q) (hwH : w ≤ H)
    (he : (x.n : ℝ)/q*w < E) (hb : (q : ℝ)*B < w*(E - (x.n : ℝ)/q*w)^2) :
    |window (row (Ioc (z+x.i) (z+x.i+x.n)) x.R a) x.L y - (x.n : ℝ)/q*x.L| < E := by
  refine persistence_upper (row_nonneg _ _ _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    hxL ?_ y hw hwq hwH he hb
  intro j hj
  have h₁ : ({x with L := j} : Choice).valid (2*H) r K := ⟨hx.1,hj,hx.2.2⟩
  simpa only [V] using good ha hc hg h₁

theorem cubic {x : Choice} (hx : x.valid (2*H) r K) (hxn : x.n ≤ H) (hxL : x.L ≤ H)
    (hH : 0 < H) (hHq : H ≤ q)
    (ha : a < q) (hc : a.Coprime q) (hg : a ∉ flagged q z (2*H) r K B)
    (y : ZMod q) {s : ℝ} (hs : 0 < s) (hle : s ≤ 1)
    (hb : B < (49/512 : ℝ) * s^3 * (H/(q : ℝ)) * ((H : ℝ)^2/q)^2) :
    |window (row (Ioc (z+x.i) (z+x.i+x.n)) x.R a) x.L y - (x.n : ℝ)/q*x.L| <
      s * (H : ℝ)^2 / q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hHq' : (H : ℝ) ≤ q := by exact_mod_cast hHq
  have hn : (x.n : ℝ) ≤ H := by exact_mod_cast hxn
  have h : (x.n : ℝ)/q*(s*H/8) ≤ s*H^2/q/8 := by
    field_simp
    exact hn
  have he : 0 < s*(H : ℝ)^2/q := by positivity
  have hsH := mul_le_mul_of_nonneg_right hle hH'.le
  refine discrepancy_test hx hxL ha hc hg y (w := s*H/8) (by positivity)
    (by linarith) (by linarith) (by linarith) ?_
  have hh : (7/8:ℝ) * (s*H^2/q) ≤ s*H^2/q - x.n/(q:ℝ)*(s*H/8) := by linarith
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hh 2) (by positivity : 0 ≤ s*H/8))
  convert mul_lt_mul_of_pos_left hb hq using 1
  field_simp
  ring

end BeyondBox.CommonFrequency
