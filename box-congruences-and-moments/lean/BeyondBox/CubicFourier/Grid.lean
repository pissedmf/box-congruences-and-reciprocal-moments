module

public import BeyondBox.CubicFourier.Terminal
public import BeyondBox.CubicFourier.Analytic

/-!
# The three local factors over the two-dimensional progression
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open SquareAlgebra

variable {X : Type*} [AddCommGroup X] {p q r : ℕ}

/-- The two-dimensional progression at the three prime squares. The weight is
kept separate so that it can be translated in both differencing steps. -/
structure Grid (X : Type*) [AddCommGroup X] (p q r : ℕ) where
  S : Finset X
  w : X → ℂ
  bound : ∀ x, ‖w x‖ ≤ 1
  first : Site X p
  second : Site X q
  third : Site X r

def frequency {n : ℕ} (c : ZMod (n ^ 2)) (s : Bool) (h : ℕ) : ZMod (n ^ 2) :=
  if s then ((h + 1 : ℕ) : ZMod (n ^ 2)) * c else -(((h + 1 : ℕ) : ZMod (n ^ 2)) * c)

theorem frequency_unit [Fact r.Prime] {c : ZMod (r ^ 2)} (hc : reduce r c ≠ 0)
    (s : Bool) {h : ℕ} (hh : h + 1 < r) : reduce r (frequency c s h) ≠ 0 := by
  have h0 : ((h + 1 : ℕ) : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hh
  cases s
  · change reduce r (-(((h + 1 : ℕ) : ZMod (r ^ 2)) * c)) ≠ 0
    rw [map_neg, map_mul, map_natCast]
    exact neg_ne_zero.mpr (mul_ne_zero h0 hc)
  · change reduce r (((h + 1 : ℕ) : ZMod (r ^ 2)) * c) ≠ 0
    rw [map_mul, map_natCast]
    exact mul_ne_zero h0 hc

variable [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]

namespace Grid

def value (T : Grid X p q r) (L : ℝ) (a : ZMod (p ^ 2)) (b : ZMod (q ^ 2)) (c : ZMod (r ^ 2)) :=
  (∑ x ∈ T.S, T.first.factor a x * (T.second.factor b x * (T.w x * T.third.factor c x))) /
    (L : ℂ) ^ 2

def mode (T : Grid X p q r) (L : ℝ) (a : ZMod (p ^ 2)) (b : ZMod (q ^ 2)) (c : ZMod (r ^ 2))
    (s : Bool) (h : ℕ) :=
  T.value L (frequency a s h) (frequency b s h) (frequency c s h)

def plain (T : Grid X p q r) (L : ℝ) := (∑ x ∈ T.S, T.w x) / (L : ℂ) ^ 2

variable {L M : ℝ}

private theorem normalize (hL : 0 < L) (z : ℂ) (C : ℝ) :
    ‖z / (L : ℂ) ^ 2‖ ≤ C ↔ ‖z‖ ≤ C * L ^ 2 := by
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL.le,
    div_le_iff₀ (sq_pos_of_pos hL)]

theorem trivial_bound (T : Grid X p q r) (hL : 0 < L) (hs : (#T.S : ℝ) ≤ M * L ^ 2)
    (hp : 5 ≤ p) (hq : 5 ≤ q) (hr : 5 ≤ r) (a : ZMod (p ^ 2)) (b : ZMod (q ^ 2))
    (c : ZMod (r ^ 2)) : ‖T.value L a b c‖ ≤ 27 * M := by
  rw [value, normalize hL]
  have hbound (x) : ‖T.first.factor a x * (T.second.factor b x * (T.w x * T.third.factor c x))‖ ≤
      3 * (3 * (1 * 3)) := by
    simp only [norm_mul]
    exact mul_le_mul (G_bound hp _ _) (mul_le_mul (G_bound hq _ _)
      (mul_le_mul (T.bound x) (G_bound hr _ _) (norm_nonneg _) zero_le_one)
      (by positivity) (by norm_num)) (by positivity) (by norm_num)
  exact (sum_bound hbound T.S).trans
    ((mul_le_mul_of_nonneg_right hs (by norm_num)).trans_eq (by ring))

/-- Input for the two prime-square steps. -/
structure Hard (T : Grid X p q r) (H m l M : ℝ) (d : ℕ) where
  W : Windows X (Plane r) T.S T.w M ((H / m) ^ 2) (delta H l)
  first_period : ∀ t ∈ W.T, T.first.map t = 0
  second_period : ∀ t ∈ W.U, T.second.map t = 0
  terminal : SquareInput W T.third M d

theorem hard_bound {T : Grid X p q r} {H m κ l : ℝ} {d : ℕ} (P : Hard T H m l M d)
    (hH : 1 ≤ H) (hm : 0 < m) (hm' : m ≤ H ^ l) (hk : 3 / 2 < κ) (hu : κ < 25 / 16)
    (hl : 0 < l) (hp : 5 ≤ p) (hq : 5 ≤ q) (hr : 5 ≤ r)
    (hr₁ : H ^ (κ - 13 / 16) ≤ r) (hr₂ : (r : ℝ) ≤ 2 * H ^ (κ - 13 / 16))
    (a : ZMod (p ^ 2)) (b : ZMod (q ^ 2)) (c : ZMod (r ^ 2))
    (hc : reduce r c ≠ 0) (s : Bool) (n : ℕ) (hn : (n : ℝ) + 1 < low H) :
    ‖T.mode (H / m) a b c s n‖ ≤ loss M (terminalLoss M d) * delta H l := by
  have hL : 0 < H / m := div_pos (by linarith) hm
  have hM := P.W.hM
  have hnr : n + 1 < r := by
    have hlow : low H ≤ (r : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hH (by linarith : (3 / 8 : ℝ) ≤ κ - 13 / 16)).trans hr₁
    exact_mod_cast hn.trans_le hlow
  have hsc := terminal_saving hH hm hm' hk hu hl hr₁ hr₂
  have ht := terminal_four hr hM P.terminal hsc.1 hsc.2 _ (frequency_unit hc s hnr)
  rw [mode, value, normalize hL]
  refine (twice P.W (T.first.factor (frequency a s n)) (T.second.factor (frequency b s n))
    _ (by unfold terminalLoss; positivity) T.bound (fun _ => G_bound hp _ _)
    (fun _ => G_bound hq _ _) (fun _ => G_bound hr _ _)
    (fun t h => T.first.period _ (P.first_period t h))
    (fun t h => T.second.period _ (P.second_period t h)) ht).trans_eq ?_
  ring

def InBand (H : ℝ) (n : ℕ) : Prop :=
  5 ≤ n ∧ low H ≤ n ∧ (n : ℝ) ≤ 2 * H ^ (3 / 4 : ℝ)

/-- Three zero-mode windows. Trivial factors may be assigned any small shifts. -/
structure Ordinary (T : Grid X p q r) (H m M : ℝ) where
  W₁ : Windows X (Plane p) T.S T.w M ((H / m) ^ 2) (zeroDelta H)
  W₂ : Windows X (Plane q) T.S T.w M ((H / m) ^ 2) (zeroDelta H)
  W₃ : Windows X (Plane r) T.S T.w M ((H / m) ^ 2) (zeroDelta H)
  per₁₂ : ∀ t ∈ W₂.T, red (T.first.map t) = 0
  per₁₃ : ∀ t ∈ W₃.T, red (T.first.map t) = 0
  per₂₃ : ∀ t ∈ W₃.U, red (T.second.map t) = 0
  data₁ : ReducedInput W₁ T.first M M
  data₂ : ReducedInput W₂ T.second M M
  data₃ : ReducedInput W₃ T.third M M

theorem ordinary_bound {T : Grid X p q r} {H m l : ℝ} (P : Ordinary T H m M)
    (hH : 1 ≤ H) (hm : 0 < m) (hm' : m ≤ H ^ l) (hl : l < 1 / 100)
    (hp : InBand H p) (hq : InBand H q) (hr : InBand H r) :
    ‖T.value (H / m) 0 0 0 - T.plain (H / m)‖ ≤ 3 * loss M (zeroLoss M M) * zeroDelta H := by
  have hL : 0 < H / m := div_pos (by linarith) hm
  have hM := P.W₁.hM
  have h₁ := zero_saving hH hm hm' hl hp.2.1 hp.2.2
  have h₂ := zero_saving hH hm hm' hl hq.2.1 hq.2.2
  have h₃ := zero_saving hH hm hm' hl hr.2.1 hr.2.2
  rw [value, plain, ← sub_div, normalize hL]
  refine (zero_mode P.W₁ P.W₂ P.W₃ (T.first.factor 0) (T.second.factor 0) (T.third.factor 0)
    (by unfold zeroLoss; positivity) T.bound (fun _ => G_bound hp.1 _ _)
    (fun _ => G_bound hq.1 _ _) (T.first.center_bound hp.1)
    (T.second.center_bound hq.1) (T.third.center_bound hr.1)
    (fun t h => T.first.red_period hp.1 (P.per₁₂ t h))
    (fun t h => T.first.red_period hp.1 (P.per₁₃ t h))
    (fun t h => T.second.red_period hq.1 (P.per₂₃ t h))
    (reduced_four hp.1 hM hM hL.le P.data₁ h₁.1 h₁.2.1 h₁.2.2)
    (reduced_four hq.1 hM hM hL.le P.data₂ h₂.1 h₂.2.1 h₂.2.2)
    (reduced_four hr.1 hM hM hL.le P.data₃ h₃.1 h₃.2.1 h₃.2.2)).trans_eq ?_
  ring

end Grid

end BeyondBox.CubicFourier
