module

public import BeyondBox.Dilation.Absolute
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A finite family of smooth cutoffs for all left endpoints
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Divisor BeyondBox.Pairs.Fourier
open scoped ContDiff Topology

namespace Dilation

variable {A B C D X δ t l q k K c u ε : ℝ} {r : ℚ} {Y i n : ℕ} {S : Finset ℕ}

variable {F : ℝ → ℝ} {L h s z : ℝ} {T : Finset (ℝ → ℝ)} {w : ℕ}

structure Test (F : ℝ → ℝ) : Prop where
  support : HasCompactSupport F
  smooth : ContDiff ℝ ∞ F
  nonneg : ∀ z, 0 ≤ F z
  bounded : ∀ z, F z ≤ 1

structure Covers (s A h : ℝ) (F : ℝ → ℝ) : Prop where
  inner : ∀ z, s ≤ z → z ≤ A → F z = 1
  outer : ∀ z, F z ≠ 0 → s-h ≤ z ∧ z ≤ A+h

theorem single (hs : s ≤ A) (hh : 0 < h) :
    ∃ F, Test F ∧ ∀ y, |y-s| ≤ h/4 → Covers y A h F := by
  let f : ContDiffBump ((s+A)/2) :=
    ⟨(A-s)/2+h/4,(A-s)/2+h/2,by linarith,by linarith⟩
  refine ⟨f,⟨f.hasCompactSupport,f.contDiff,fun _ => f.nonneg,fun _ => f.le_one⟩,?_⟩
  intro y hy
  rw [abs_le] at hy
  constructor
  · intro z hyz hz
    apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    dsimp [f]
    constructor <;> linarith
  intro z hz
  have he := lt_of_not_ge fun e => hz (f.zero_of_le_dist e)
  rw [Real.dist_eq,abs_lt] at he
  dsimp [f] at he
  constructor <;> linarith

theorem cover (L A : ℝ) (hh : 0 < h) :
    ∃ T : Finset (ℝ → ℝ), (∀ F ∈ T, Test F) ∧
      ∀ s, L ≤ s → s ≤ A → ∃ F ∈ T, Covers s A h F := by
  obtain ⟨S,hS,hf,hu⟩ := (isCompact_Icc (a:=L) (b:=A)).finite_cover_balls
    (by positivity : 0 < h/4)
  choose! F hF using fun s (hs : s ∈ S) => single (hS hs).2 hh
  refine ⟨hf.toFinset.image F,?_,?_⟩
  · intro G hG
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hG
    exact (hF x (hf.mem_toFinset.mp hx)).1
  intro s hl ha
  obtain ⟨x,hx,hxs⟩ := Set.mem_iUnion₂.mp (hu ⟨hl,ha⟩)
  rw [Metric.mem_ball,Real.dist_eq] at hxs
  exact ⟨F x,mem_image_of_mem _ (hf.mem_toFinset.mpr hx),(hF _ hx).2 _ hxs.le⟩

end Dilation

end BeyondBox.Pairs
