module

public import BeyondBox.Strips.Long

/-!
# Running the comparison in both directions
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

open BeyondBox.Pairs.Dilation (sample tile)
open scoped Topology

variable {c u F Z Y q : ℝ} {S T E M : Finset ℕ} {w m d : ℕ}
  {L : Finset (ℕ × ℕ)}

variable {η z x y a b' : ℝ}

theorem drift_zero (C K : ℝ) (he : 0 < ε) (n : ℕ) :
    Tendsto (fun J => Partition.drift C K ε J n) atTop (𝓝 0) := by
  have h₀ : 0 < 46*(ε/2500) := by positivity
  have ht := ((vanishes 2 h₀).add (vanishes 1 h₀)).const_mul
    ((n:ℝ)*K*sieveConstant C)
  simp only [mul_zero,add_zero] at ht
  refine ht.congr (fun x => ?_)
  unfold term Partition.drift base
  rw [show -(46*(ε/2500))*x = -46*(ε/2500*x) by ring]
  ring

theorem both (mt : Mertens) (a : Average W) (hw : 1 ≤ W)
    (g : Setup C X J H ε K c u r M) (hC : C ≤ exp J) (l : Partition ε J n)
    (hm : Distributed (coeff C) X H J ε M) (f : Fits C J A B)
    (hM : M = sample r u (c/H) X (exp (A+B))) (he : 0 < η)
    (hs : |l.smooth M η X A B - l.smooth M η X (A-shiftSize J) (B+shiftSize J)| ≤
      X/H*Y) (ht : Y + remainder C K W J ε n < Z) :
    amount r u c X H A B ≤
      amount r u c X H (A+η-shiftSize J) (B+η+shiftSize J) + Z ∧
    amount r u c X H (A-shiftSize J) (B+shiftSize J) ≤
      amount r u c X H (A+η) (B+η) + Z := by
  have hx := g.xp
  have hp := g.hp
  have h : 0 < X/H := by positivity
  have hh := g.total (f.small hx g.big) hC a hw mt l hm
  have hl := g.total (f.long hx g.big) hC a hw mt l hm
  have h₁ := l.transfer hx he hM hh hs
  have he' : M = sample r u (c/H) X (exp (A-shiftSize J+(B+shiftSize J))) := by
    rw [show A-shiftSize J+(B+shiftSize J)=A+B by ring,hM]
  rw [abs_sub_comm] at hs
  have h₂ := l.transfer hx he he' hl hs
  rw [show A-shiftSize J+η = A+η-shiftSize J by ring,
    show B+shiftSize J+η = B+η+shiftSize J by ring] at h₁
  have hy := mul_le_mul_of_nonneg_left ht.le h.le
  unfold amount
  constructor <;> rw [div_le_iff₀ h,add_mul,div_mul_cancel₀ _ h.ne'] <;> linarith only [hy,h₁,h₂]

end Thin

end BeyondBox.Pairs
