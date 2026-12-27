module

public import BeyondBox.SphereBands.Dense
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Tactic.FieldSimp

/-!
# Irreducibility of the nonzero affine sphere by rational paths
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.SphereBands


namespace Quadric

variable {d : ℕ} {r : ℂ}

/-- Clear a common denominator along a rational path. Evaluation is
claimed only away from its poles. -/
theorem clear_path (g : Fin d → Poly) (s : Poly) (F : MvPolynomial (Fin d) ℂ) :
    ∃ (A : Poly) (n : ℕ), ∀ z : ℂ, ev z s ≠ 0 →
      ev z A = ev z s ^ n * eval (fun i => ev z (g i) / ev z s) F := by
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, fun _ _ => by simp⟩
  | add P Q hp hq =>
    obtain ⟨A, n, ha⟩ := hp
    obtain ⟨B, m, hb⟩ := hq
    refine ⟨A * s^m + B * s^n, n+m, fun z hz => ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ha z hz, hb z hz, map_add, pow_add]
    ring
  | mul_X P i hp =>
    obtain ⟨A, n, ha⟩ := hp
    refine ⟨A * g i, n+1, fun z hz => ?_⟩
    rw [map_mul, ha z hz, map_mul, eval_X, pow_succ]
    field_simp

theorem level_arc (hd : 3 ≤ d) (hr : r ≠ 0) {x y : Fin d → ℂ}
    (hx : x ∈ level (r^2)) (hy : y ∈ level (r^2)) :
    ∃ (g : Fin d → Poly) (s : Poly),
      ev 0 s = 1 ∧ ev 1 s = 1 ∧
      (∀ i, ev 0 (g i) = x i) ∧ (∀ i, ev 1 (g i) = y i) ∧
      ∀ z, ev z s ≠ 0 → (fun i => ev z (g i) / ev z s) ∈ level (r^2) := by
  have hn (w : Fin d → ℂ) (hw : w ∈ level (r^2)) : q (fun j => r⁻¹*w j) = 1 := by
    rw [scale, show q w = r^2 from hw, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr)]
  obtain ⟨B⟩ := arc hd (hn x hx) (hn y hy)
  refine ⟨fun i => C r * B.p i, B.s, B.s0, B.s1, ?_, ?_, ?_⟩
  · intro i
    rw [map_mul, ev_const, B.start, mul_inv_cancel_left₀ hr]
  · intro i
    rw [map_mul, ev_const, B.finish, mul_inv_cancel_left₀ hr]
  intro z hz
  have he (i : Fin d) : ev z (C r * B.p i) / ev z B.s = (r / ev z B.s) * ev z (B.p i) := by
    rw [map_mul, ev_const, div_mul_eq_mul_div]
  change q _ = r^2
  simp_rw [he]
  rw [scale, B.norm, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hz)]

/-- The two residual equations obtained by restricting forms to the
quadric have simultaneous nonzero evaluation whenever each is proper. -/
theorem meet_level (hd : 3 ≤ d) (hr : r ≠ 0)
    {P Q : MvPolynomial (Fin d) ℂ}
    (hp : ∃ x ∈ level (r^2), eval x P ≠ 0)
    (hq : ∃ y ∈ level (r^2), eval y Q ≠ 0) :
    ∃ z ∈ level (r^2), eval z (P*Q) ≠ 0 := by
  obtain ⟨x, hx, hp⟩ := hp
  obtain ⟨y, hy, hq⟩ := hq
  obtain ⟨g, s, h0, h1, hx', hy', he⟩ := level_arc hd hr hx hy
  obtain ⟨A, n, ha⟩ := clear_path g s P
  obtain ⟨B, m, hb⟩ := clear_path g s Q
  have hu : ev 0 (A*s) ≠ 0 := by
    rw [map_mul, ha 0 (by rw [h0]; exact one_ne_zero)]
    simpa [h0, hx'] using hp
  have hv : ev 1 B ≠ 0 := by
    rw [hb 1 (by rw [h1]; exact one_ne_zero)]
    simpa [h1, hy'] using hq
  obtain ⟨z, hz, hz'⟩ := intersect hu hv
  rw [map_mul, mul_ne_zero_iff] at hz
  have hs := hz.2
  rw [ha z hs] at hz
  rw [hb z hs] at hz'
  refine ⟨_, he z hs, ?_⟩
  rw [map_mul]
  exact mul_ne_zero (mul_ne_zero_iff.mp hz.1).2 (mul_ne_zero_iff.mp hz').2

theorem level_prime (hd : 3 ≤ d) (hr : r ≠ 0) :
    (vanishingIdeal ℂ (level (d := d) (r^2))).IsPrime := by
  have h (F : MvPolynomial (Fin d) ℂ) :
      F ∉ vanishingIdeal ℂ (level (r^2)) ↔ ∃ x ∈ level (r^2), eval x F ≠ 0 := by
    simp only [mem_vanishingIdeal_iff, aeval_eq_eval]
    push Not
    rfl
  constructor
  · intro ht
    let i : Fin d := ⟨0, by omega⟩
    have hx : (fun j => if j = i then r else 0) ∈ level (r^2) := by
      change (∑ j, (if j = i then r else 0)^2) = r^2
      simp [ite_pow]
    exact (h 1).mpr ⟨_, hx, by simp⟩ (by rw [ht]; exact Submodule.mem_top)
  intro P Q hm
  by_contra! he
  exact (h _).mpr (meet_level hd hr ((h _).mp he.1) ((h _).mp he.2)) hm

end Quadric

end BeyondBox.SphereBands
