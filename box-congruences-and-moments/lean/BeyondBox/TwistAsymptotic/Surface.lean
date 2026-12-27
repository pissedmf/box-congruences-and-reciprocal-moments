module

public import BeyondBox.TwistAsymptotic.Rows
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Mapping same-twist pairs into a nonsingular quartic surface
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- `(x,y,z)` represents the projective point `[x : 1 : zy : z]`.
An arbitrary integral representative of norm at most H suffices. -/
def smallProjective (H : ℝ) (x y z : ℚ) : Prop :=
  ∃ a b c d : ℤ, b ≠ 0 ∧ d ≠ 0 ∧ x = (a : ℚ) / b ∧ y = (c : ℚ) / d ∧
    z = (d : ℚ) / b ∧ |(a : ℝ)| ≤ H ∧ |(b : ℝ)| ≤ H ∧ |(c : ℝ)| ≤ H ∧ |(d : ℝ)| ≤ H

def offSurface (A B u : ℚ) (H : ℝ) (p : ℚ × ℚ × ℚ) : Prop :=
  smallProjective H p.1 p.2.1 p.2.2 ∧
  quartic A B (p.2.2 * p.2.1) p.2.2 = u ^ 2 * quartic A B p.1 1 ∧
  ¬ OnLine A B u p.1 p.2.1

/-- External input, in a chart. Salberger's Theorem 0.5 for degree four,
including the bounded contribution from nonrational lines containing
a rational point. Constants are uniform in the nonzero rational ratio. -/
def SalbergerBound (A B : ℚ) : Prop :=
  ∃ C H₀ : ℝ, 0 < C ∧ ∀ (u : ℚ) (H : ℝ), u ≠ 0 → H₀ ≤ H →
    ∀ T : Finset (ℚ × ℚ × ℚ), (∀ p ∈ T, offSurface A B u H p) →
      (T.card : ℝ) ≤ C * H ^ (3 / 2 : ℝ) * Real.log H ^ 4

/-- Integer representatives and ranges for the square part and height. -/
structure ShortRows (A B : ℚ) (D : Finset ℕ) (S : ℕ → Finset ℚ) (W H : ℝ) where
  a : ℚ → ℤ
  b : ℚ → ℤ
  m : ℚ → ℕ
  M : Finset ℕ
  card : (M.card : ℝ) ≤ W
  nz : ∀ k ∈ M, k ≠ 0
  rep : ∀ d ∈ D, ∀ x ∈ S d, m x ∈ M ∧ b x ≠ 0 ∧ x = (a x : ℚ) / b x ∧
    |(a x : ℝ)| ≤ H ∧ |(b x : ℝ)| ≤ H ∧
    quartic A B (a x) (b x) = (d : ℚ) * (m x : ℚ) ^ 2

namespace ShortRows

variable {A B : ℚ} {D : Finset ℕ} {S : ℕ → Finset ℚ} {W H : ℝ}
  (s : ShortRows A B D S W H)

def pairs (k l : ℕ) : Finset (Σ _d : ℕ, ℚ × ℚ) :=
  D.sigma fun d => ((S d) ×ˢ (S d)).filter fun p =>
    s.m p.1 = k ∧ s.m p.2 = l ∧ ¬ OnLine A B ((l : ℚ) / k) p.1 p.2

theorem pairs_card (k l : ℕ) :
    ((s.pairs k l).card : ℝ) = ∑ d ∈ D, offPairs A B (S d) s.m k l := by
  rw [pairs, card_sigma, Nat.cast_sum]
  apply sum_congr rfl
  intro d _
  rw [offPairs, ← sum_boole, sum_product]

def chart (p : Σ _d : ℕ, ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (p.2.1, p.2.2, (s.b p.2.2 : ℚ) / s.b p.2.1)

theorem chart_inj (k l : ℕ) : Set.InjOn s.chart (s.pairs k l : Set (Σ _d : ℕ, ℚ × ℚ)) := by
  rintro ⟨d, x, y⟩ hp ⟨e, x', y'⟩ hq he
  have hxx : x = x' := congrArg Prod.fst he
  have hyy : y = y' := congrArg (fun z => z.2.1) he
  subst x' y'
  simp only [Finset.mem_coe, pairs, mem_sigma, mem_filter, mem_product] at hp hq
  obtain ⟨hm, _, _, _, _, hd⟩ := s.rep d hp.1 x hp.2.1.1
  obtain ⟨_, _, _, _, _, he'⟩ := s.rep e hq.1 x hq.2.1.1
  have hn : (s.m x : ℚ) ≠ 0 := by exact_mod_cast s.nz _ hm
  have heq : (d : ℚ) = e := mul_right_cancel₀ (pow_ne_zero 2 hn) (hd.symm.trans he')
  have : d = e := by exact_mod_cast heq
  rw [this]

theorem chart_mem {k l : ℕ} {p : Σ _d : ℕ, ℚ × ℚ} (hp : p ∈ s.pairs k l) :
    offSurface A B ((l : ℚ) / k) H (s.chart p) := by
  rcases p with ⟨d, x, y⟩
  simp only [pairs, mem_sigma, mem_filter, mem_product] at hp
  obtain ⟨hd, ⟨hx, hy⟩, rfl, rfl, hn⟩ := hp
  obtain ⟨hm, hb, hx', haH, hbH, h₁⟩ := s.rep d hd x hx
  obtain ⟨_, hd', hy', hcH, hdH, h₂⟩ := s.rep d hd y hy
  refine ⟨⟨s.a x, s.b x, s.a y, s.b y, hb, hd', hx', hy', rfl, haH, hbH, hcH, hdH⟩, ?_, hn⟩
  have hb' : (s.b x : ℚ) ≠ 0 := by exact_mod_cast hb
  have hd'' : (s.b y : ℚ) ≠ 0 := by exact_mod_cast hd'
  have hk' : (s.m x : ℚ) ≠ 0 := by exact_mod_cast s.nz _ hm
  have hx'' : (s.b x : ℚ) * x = s.a x := by
    exact (mul_comm _ _).trans ((eq_div_iff hb').mp hx')
  have hy'' : (s.b y : ℚ) * y = s.a y := by
    exact (mul_comm _ _).trans ((eq_div_iff hd'').mp hy')
  dsimp only [chart]
  apply mul_left_cancel₀ (pow_ne_zero 4 hb')
  rw [← quartic_scale, ← mul_assoc, mul_div_cancel₀ _ hb', hy'', h₂,
      mul_left_comm, ← quartic_scale, hx'', mul_one, h₁]
  field_simp

end ShortRows
end BeyondBox.TwistAsymptotic
