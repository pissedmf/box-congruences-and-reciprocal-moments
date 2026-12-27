module

public import BeyondBox.TwistAsymptotic.RankOne

/-!
# Recovering unsigned labels on a Mordell-Weil line
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistAsymptotic

variable {G : Type*} [AddCommGroup G]

/-- A nonzero point of order dividing two cannot fix a nontorsion
direction, since the equality up to sign would imply 4P = 0. -/
theorem fixed_implies_four {P T : G} (hT : T ≠ 0) (h₂ : 2 • T = 0)
    (h : P + T = P ∨ P + T = -P) : 4 • P = 0 := by
  rcases h with hp | hp
  · exact False.elim (hT (add_left_cancel (hp.trans (add_zero P).symm)))
  · have he : 2 • P = -T := by
      rw [two_nsmul]
      apply eq_neg_iff_add_eq_zero.mpr
      rw [add_assoc, hp, add_neg_cancel]
    rw [show (4 : ℕ) = 2 * 2 by decide, mul_smul, he, smul_neg, h₂, neg_zero]

/-- Data on the saturated rank-one subgroup. The integer coefficient
is the free coordinate. All signs are present in the membership test. -/
structure SignedLine (G : Type*) [AddCommGroup G] (w : ℕ) (T : ℝ) (S : ℕ → Finset ℚ) where
  coefficient : G →+ ℤ
  generator : G
  primitive : coefficient generator = 1
  torsion : Fin w → G
  injective : Function.Injective torsion
  kernel : ∀ Q, coefficient Q = 0 ↔ ∃ i, torsion i = Q
  x : G → ℚ
  height : G → ℝ
  generator_pos : 0 < height generator
  opposite : ∀ P, x (-P) = x P
  detects : ∀ P Q, coefficient P ≠ 0 → coefficient Q ≠ 0 →
    x P = x Q → P = Q ∨ P = -Q
  symmetric : ∀ P, height (-P) = height P
  invariant : ∀ P i, height (P + torsion i) = height P
  quadratic : ∀ (P : G) (n : ℕ), height (n • P) = (n : ℝ) ^ 2 * height P
  mem : ∀ k : ℕ, 0 < k → ∀ y : ℚ, y ∈ S k ↔
    ∃ P, coefficient P ≠ 0 ∧ x P = y ∧ height P ≤ T / (k : ℝ) ^ 2

namespace SignedLine

variable {w : ℕ} {T : ℝ} {S : ℕ → Finset ℚ} (s : SignedLine G w T S)

def lift (p : ℕ × Fin w) := p.1 • s.generator + s.torsion p.2

theorem index_lift (p : ℕ × Fin w) : s.coefficient (s.lift p) = p.1 := by
  have hk := (s.kernel (s.torsion p.2)).mpr ⟨p.2, rfl⟩
  simp [lift, map_nsmul, s.primitive, hk]

theorem lift_height (p : ℕ × Fin w) :
    s.height (s.lift p) = (p.1 : ℝ) ^ 2 * s.height s.generator := by
  rw [lift, s.invariant, s.quadratic]

theorem label_inj :
    Set.InjOn (fun p => s.x (s.lift p)) {p : ℕ × Fin w | 0 < p.1} := by
  rintro ⟨n, i⟩ hn ⟨m, j⟩ hm he
  change 0 < n at hn
  change 0 < m at hm
  have hn' : s.coefficient (s.lift (n,i)) ≠ 0 := by rw [s.index_lift]; exact_mod_cast hn.ne'
  have hm' : s.coefficient (s.lift (m,j)) ≠ 0 := by rw [s.index_lift]; exact_mod_cast hm.ne'
  rcases s.detects _ _ hn' hm' he with h | h
  · have he' := congrArg s.coefficient h
    rw [s.index_lift, s.index_lift] at he'
    have : n = m := by exact_mod_cast he'
    subst m
    have hij : i = j := s.injective (add_left_cancel h)
    rw [hij]
  · have he' := congrArg s.coefficient h
    rw [s.index_lift, map_neg, s.index_lift] at he'
    change (n : ℤ) = -(m : ℤ) at he'
    omega

theorem positive_rep (P : G) (hp : s.coefficient P ≠ 0) :
    ∃ p : ℕ × Fin w, 0 < p.1 ∧ s.x (s.lift p) = s.x P ∧ s.height (s.lift p) = s.height P := by
  obtain ⟨Q, hq, hx, hh⟩ : ∃ Q, 0 < s.coefficient Q ∧ s.x Q = s.x P ∧ s.height Q = s.height P := by
    rcases lt_or_gt_of_ne hp with h | h
    · exact ⟨-P, by rwa [map_neg, neg_pos], s.opposite P, s.symmetric P⟩
    · exact ⟨P, h, rfl, rfl⟩
  let n := (s.coefficient Q).toNat
  have hn : (n : ℤ) = s.coefficient Q := Int.toNat_of_nonneg hq.le
  have hk : s.coefficient (Q - n • s.generator) = 0 := by
    simp [map_nsmul, s.primitive, hn]
  obtain ⟨i, hi⟩ := (s.kernel _).mp hk
  have he : s.lift (n,i) = Q := by
    change n • s.generator + s.torsion i = Q
    rw [hi, add_comm, sub_add_cancel]
  refine ⟨(n,i), ?_, ?_, ?_⟩
  · change 0 < n
    omega
  · rw [he, hx]
  · rw [he, hh]

def free : FreeLine w T (s.height s.generator) S where
  label p := s.x (s.lift p)
  inj := s.label_inj
  mem := by
    intro k hk y
    rw [s.mem k hk]
    constructor
    · rintro ⟨P, hp, rfl, hh⟩
      obtain ⟨p, ht, hx, hh'⟩ := s.positive_rep P hp
      exact ⟨p, ht, hx, by rwa [← s.lift_height, hh']⟩
    · rintro ⟨p, hp, rfl, hh⟩
      exact ⟨s.lift p, by rw [s.index_lift]; exact_mod_cast hp.ne', rfl,
        by rwa [s.lift_height]⟩

theorem correction {b : ℕ} (hT : 0 ≤ T) (hrow : (S 1).Nonempty)
    (hb : lastIndex T (s.height s.generator) ≤ b) :
    moebiusTotal b (fun k => (S k).card) = (w : ℝ) :=
  s.free.inversion hT s.generator_pos hrow hb

end SignedLine
end BeyondBox.TwistAsymptotic
