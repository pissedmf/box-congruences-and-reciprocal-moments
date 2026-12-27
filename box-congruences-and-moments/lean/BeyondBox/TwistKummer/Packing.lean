module

public import BeyondBox.TwistKummer.Descent
public import BeyondBox.TwistKummer.Grid

/-!
# Packing on a real surface after uniform separation
-/

@[expose] public section

noncomputable section

open Finset Real BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.TwistKummer

variable {S J : Type*} {pairs : Datum → Prop} {height : S → ℝ} {δ : S → S → ℝ}
  {proper : Set S → Prop}

/-- Finitely many bounded charts on the real surface. The distance can
be scaled once so that every inverse chart has Lipschitz constant one. -/
structure Atlas (δ : S → S → ℝ) where
  n : ℕ
  chart : S → Fin n
  coord : S → Fin 2 → ℝ
  unit : ∀ p i, coord p i ∈ Set.Icc (0:ℝ) 1
  pos : ∀ p q, p ≠ q → 0 < δ p q
  controls : ∀ p q, chart p = chart q → ∃ i, δ p q ≤ |coord p i - coord q i|

/-- Rounding down two scaled coordinates. Strict inequality here permits
using the exact reciprocal separation as the mesh denominator. -/
private theorem round_gap {x y L : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hL : 0 < L)
    (h : ⌊L*x⌋₊ = ⌊L*y⌋₊) : L * |x-y| < 1 := by
  have h₁ := Nat.floor_le (mul_nonneg hL.le hx)
  have h₂ := Nat.floor_le (mul_nonneg hL.le hy)
  have h₃ := Nat.lt_floor_add_one (L*x)
  have h₄ := Nat.lt_floor_add_one (L*y)
  rw [h] at h₁ h₃
  rw [← abs_of_pos hL, ← abs_mul, abs_lt]
  constructor <;> linarith

theorem Atlas.pack (A : Atlas δ) (s : Finset S) {L : ℝ} (hL : 0 < L)
    (sep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → 1 ≤ L * δ p q) :
    (s.card : ℝ) ≤ A.n * (L+1)^2 := by
  let code : S → Fin A.n × (Fin 2 → ℕ) :=
    fun p ↦ (A.chart p, fun i ↦ ⌊L * A.coord p i⌋₊)
  refine grid_bound s code ?_ hL.le ?_
  · intro p hp q hq he
    by_contra hn
    obtain ⟨hc, hd⟩ := Prod.mk.inj he
    obtain ⟨i, hi⟩ := A.controls p q hc
    have hu := round_gap (A.unit p i).1 (A.unit q i).1 hL (congrFun hd i)
    exact hu.not_ge ((sep p hp q hq hn).trans (mul_le_mul_of_nonneg_left hi hL.le))
  · intro p _ i
    exact (Nat.floor_le (mul_nonneg hL.le (A.unit p i).1)).trans
      (mul_le_of_le_one_right hL.le (A.unit p i).2)

/-- The repulsion estimate for any fixed logarithmic height test bounded
by B on S, under the geometric model hypotheses and truncated Vojta. -/
theorem repulsion (Z : Strata J pairs proper height δ) (A : Atlas δ)
    (hv : Truncated pairs) (hh : ∀ p, 0 ≤ height p) {ε : ℝ} (he : 0 < ε) :
    ∃ E : Set S, proper E ∧ Sparse id (fun B p ↦ height p ≤ B) ε Eᶜ := by
  obtain ⟨E, hE, C, hc⟩ := Z.separation hv hh (by linarith : 0 < ε/4) Z.top
  refine ⟨E, hE, (A.n + 1 : ℝ) * (exp C + 1)^2, by positivity, ?_⟩
  intro B hB s hs
  rw [image_id]
  let L := exp (C + ε/2 * B)
  have hl : 0 < L := exp_pos _
  have hpack : (s.card : ℝ) ≤ A.n * (L+1)^2 := by
    refine A.pack s hl ?_
    intro p hp q hq hn
    have h := hc p q (Z.full p q) hn (hs p hp).1 (hs q hq).1
    have hd := A.pos p q hn
    rw [← Real.log_le_log_iff zero_lt_one (mul_pos hl hd), log_one,
      log_mul hl.ne' hd.ne']
    unfold L
    rw [log_exp]
    have hm := mul_le_mul_of_nonneg_left (add_le_add (hs p hp).2 (hs q hq).2) he.le
    linarith only [h, hm]
  have hl' : L+1 ≤ (exp C + 1) * exp (ε/2 * B) := by
    unfold L
    rw [exp_add, add_mul, one_mul]
    exact add_le_add le_rfl (one_le_exp (by positivity))
  refine hpack.trans ((mul_le_mul (show (A.n:ℝ) ≤ A.n + 1 by linarith)
    (pow_le_pow_left₀ (by positivity) hl' 2) (by positivity) (by positivity)).trans_eq ?_)
  rw [mul_pow, ← exp_natCast_mul, Nat.cast_ofNat, show 2 * (ε/2 * B) = ε * B by ring, mul_assoc]

end BeyondBox.TwistKummer
