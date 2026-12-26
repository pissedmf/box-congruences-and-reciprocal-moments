module

public import BeyondBox.Pairs.Toss

/-!
# Finite spectral approximation suffices even for sample-dependent shifts
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Octet

/-- The approximation is required only on an arbitrary finite set.
The period parameter can be as large as needed. -/
def Packet (H : ℝ → ℂ) (q C : ℝ) : Prop :=
  ∀ X : Finset ℝ, ∃ (S : Scale) (s : Finset ℤ) (a : ℤ → ℂ), S.q = q ∧
    (∀ k ∈ s, |(k:ℝ)| ≤ S.P * exp S.q) ∧
    (∀ k ∈ s, ‖a k‖ ≤ C * |(k:ℝ)| / S.P^2) ∧
    ∀ y ∈ X, ‖H y - poly s a (y/S.P)‖ ≤ C * exp (-10080*q)

namespace Experiment

variable {R : Experiment BoxIndex} {q C : ℝ} {H : ℝ → ℂ}

structure Admissible (R : Experiment BoxIndex) (q : ℝ) : Prop where
  many : ∀ j, 1.999*q ≤ R.count j
  decay : ∀ j z, exp q < |z| * exp (q * level j) → |z| ≤ 16 * exp q →
    |(R.bins j).oscillation (2*z)| ≤ allowance

theorem Admissible.regular (h : R.Admissible q) {S : Scale} (hs : S.q = q) :
    S.Regular (R.rescale S.P) := by
  subst q
  refine ⟨h.many,?_⟩
  intro j z hl hu
  have he (a : R.α j) : 2*S.P*z*((R.bins j).angle a / S.P) = 2*z*(R.bins j).angle a := by
    have := S.period_pos
    field_simp
  simp only [rescale,Bin.oscillation,he]
  exact h.decay j z hl hu

theorem pullback {α : Type*} [Fintype α] (f : α → ℝ) (hH : Packet H q C) :
    ∃ (S : Scale) (s : Finset ℤ) (a : ℤ → ℂ), S.q = q ∧
    (∀ k ∈ s, |(k:ℝ)| ≤ S.P * exp S.q) ∧
    (∀ k ∈ s, ‖a k‖ ≤ C * |(k:ℝ)| / S.P^2) ∧
    ∀ z, ‖H (f z) - poly s a (f z/S.P)‖ ≤ C * exp (-10080*q) := by
  obtain ⟨S,s,a,hs,ht,ha,hb⟩ := hH (univ.image f)
  exact ⟨S,s,a,hs,ht,ha,fun z => hb _ (mem_image_of_mem f (mem_univ z))⟩

theorem sample (h : R.Admissible q) (hC : 0 ≤ C) (hH : Packet H q C)
    (x : R.Sample → ℝ) :
    R.law.avg (fun w => ‖R.toss w (x w) H‖) ≤ (sumConstant C + C) * exp (-10080*q) := by
  let loc (z : R.Sample × Finset R.Slot) := x z.1 + phase (R.position z.1) z.2
  obtain ⟨S,s,a,he,hs,ha,hb⟩ := pullback loc hH
  subst q
  have hu (w : R.Sample) : ‖R.toss w (x w) H‖ ≤
      ‖poly s ((R.rescale S.P).filterCoeff a w) (x w/S.P)‖ + C * exp (-10080*S.q) := by
    rw [← R.toss_poly]
    refine R.toss_bound w (x w) ?_
    intro t
    exact hb (w,t)
  refine (R.law.mono hu).trans ?_
  rw [Law.add,Law.constant,add_mul]
  exact add_le_add (S.discrete (h.regular rfl) hC hs ha (fun w => x w/S.P)) le_rfl

end Experiment

end BeyondBox.Pairs
