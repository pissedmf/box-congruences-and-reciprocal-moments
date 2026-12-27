module

public import BeyondBox.PellGaps.Scale
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Field

/-!
# The lower liminf from finite quadratic-form inequalities
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Filter
open scoped Topology

def spacingLiminf (α : ℝ) := liminf (scaled α) atTop

namespace Quad
variable (Q : Quad)

def lowerSeq (r : Bool) (N : ℕ) : ℝ :=
  Q.minimum r / (Q.S + Q.A / (2 * (N : ℝ)^2))

theorem lowerSeq_le (r : Bool) {N : ℕ} (hN : 2 ≤ N) :
    Q.lowerSeq r N ≤ scaled Q.α N := by
  have hs := Q.S_pos
  have ha := Q.A_pos
  exact (div_le_iff₀ (by positivity : 0 < Q.S + Q.A / (2 * (N : ℝ)^2))).mpr (Q.lower r hN)

theorem lowerSeq_tendsto (r : Bool) :
    Tendsto (Q.lowerSeq r) atTop (𝓝 ((Q.minimum r : ℝ) / Q.S)) := by
  have ht : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)^2) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ ↦ (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    rcases n.eq_zero_or_pos with h|h
    · simp [h]
    · have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from h)
      nlinarith
  have h0 := (tendsto_const_nhds (x := (Q.A : ℝ))).div_atTop ht
  have h1 := (tendsto_const_nhds (x := Q.S)).add h0
  rw [add_zero] at h1
  exact tendsto_const_nhds.div h1 Q.S_pos.ne'

theorem boundedAbove :
    BddAbove {x : ℝ | ∀ᶠ n in atTop, x ≤ scaled Q.α n} := by
  obtain ⟨_,C,_,_,hC⟩ := Q.all_scales
  refine ⟨C, ?_⟩
  intro x hx
  have h : ∀ᶠ n in atTop, x ≤ scaled Q.α n := hx
  obtain ⟨n,hx',hn⟩ := (h.and (eventually_ge_atTop 2)).exists
  exact hx'.trans (hC n hn).2

theorem lower_liminf (r : Bool) :
    (Q.minimum r : ℝ) / Q.S ≤ spacingLiminf Q.α := by
  rw [spacingLiminf,liminf_eq]
  by_contra! h
  obtain ⟨y,hy,hy'⟩ := exists_between h
  have hm : ∀ᶠ n in atTop, y ≤ scaled Q.α n := by
    filter_upwards [(Q.lowerSeq_tendsto r).eventually_const_lt hy',
      eventually_ge_atTop 2] with n hn hn'
    exact hn.le.trans (Q.lowerSeq_le r hn')
  exact hy.not_ge (le_csSup Q.boundedAbove hm)

end Quad

theorem liminf_of_seq {α T : ℝ} {N : ℕ → ℕ} {U : ℕ → ℝ}
    (hn : Tendsto N atTop atTop) (hu : Tendsto U atTop (𝓝 T))
    (h : ∀ n, scaled α (N n) ≤ U n) : spacingLiminf α ≤ T := by
  rw [spacingLiminf,liminf_eq]
  have hl : ∀ᶠ n in atTop, 0 ≤ scaled α n :=
    Eventually.of_forall fun n ↦ mul_nonneg (sq_nonneg _) (gap_bounds _ n).1
  refine csSup_le ⟨0,hl⟩ ?_
  intro x hx
  have hx' : ∀ᶠ n in atTop, x ≤ scaled α n := hx
  by_contra! hxt
  obtain ⟨n,hx'',hu'⟩ := ((hn.eventually hx').and (hu.eventually_lt_const hxt)).exists
  exact hu'.not_ge (hx''.trans (h n))

end BeyondBox.PellGaps
