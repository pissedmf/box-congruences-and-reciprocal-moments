module

public import BeyondBox.CrossBase.Main

/-!
# Large prime losses and exceptional groups leave exactly the required tests
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistCrossing

open BeyondBox.CrossBase BeyondBox.TwistAsymptotic

variable {A B : ℤ} {P : ℕ} {s : Scale} {K X μ : ℝ} {n : ℕ}

def LargeBounds (A B : ℤ) (s : Scale) (S : Finset Entry) : Prop :=
  ((S.filter (BigSquare A B s)).card : ℝ) ≤
    s.t * (1 + (s.t ^ 1000) ^ 2 / (s.W * s.R * s.t ^ 5)) ∧
  ((S.filter (BigCommon s)).card : ℝ) ≤
    s.t * (s.t ^ 1000 / s.t ^ 300 + (s.t ^ 1000) ^ 2 / (s.t ^ 540 * s.R))

theorem late (S : Finset Entry) (hv : ∀ y ∈ S, Valid A B K P s y)
    (hl : LargeBounds A B s S) (hg : Nonempty (Groups s S)) :
    ∃ D : LateLoss Entry GroupIndex s.t s.W s.R (s.t ^ 300),
      ∀ y ∈ S, y ∉ D.rejected → Survives A B K P s y := by
  obtain ⟨g⟩ := hg
  let D : LateLoss Entry GroupIndex s.t s.W s.R (s.t ^ 300) :=
    { squares := S.filter (BigSquare A B s)
      common := S.filter (BigCommon s)
      groups := g.groups
      M := g.M
      failures := g.failures
      range := g.range
      weights := g.weights
      radicalSquares := hl.1
      radicalCommon := hl.2 }
  refine ⟨D, ?_⟩
  intro y hy hn
  obtain ⟨hz, hr⟩ := hv y hy
  simp only [LateLoss.rejected, LateLoss.exceptional, D, mem_union, mem_filter, mem_biUnion] at hn
  refine ⟨hz, hr.toTest, hr.qcop, hr.jcop, ?_, ?_⟩
  · intro p hp hj
    rcases le_or_gt (p : ℝ) (s.t ^ 270) with h | h
    · exact hn (Or.inr (mem_biUnion.mp (g.cover y hy ⟨p, hp, h, hj⟩)))
    · exact hn (Or.inl (Or.inr ⟨hy, p, hp, h, hj⟩))
  · intro p hp hprim hs
    rcases le_or_gt (p : ℝ) (s.t ^ 5) with h | h
    · exact hr.small p hp h hprim hs
    · exact hn (Or.inl (Or.inl ⟨hy, hprim, p, hp, h, hs⟩))

theorem scale_bounds (s : Scale) : Scales s.t s.W s.R (s.t ^ 300) := by
  have ht := zero_lt_one.trans_le s.start
  refine ⟨s.start, (pow_pos ht _).trans_le s.w, s.wle, s.r, ?_, le_rfl⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul]
  exact s.rle.trans (pow_le_pow_right₀ s.start (by decide))

end BeyondBox.TwistCrossing
