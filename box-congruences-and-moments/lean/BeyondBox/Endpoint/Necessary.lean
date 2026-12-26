module

public import BeyondBox.Endpoint.Annulus

/-!
# Necessity without any analytic input
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

def Centered (α : ℝ) :=
  ∀ s : ℝ, 0 < s → Tendsto (statistic α s) atTop (𝓝 s)

def Regular (α : ℝ) :=
  ∀ K : ℝ, 0 < K → ∀ᶠ r : ℚ in high, K * g r.den^3 < severity α r

theorem shrink (h : 0 < K) : ∃ t : ℝ, 0 < t ∧ t^2*K ≤ 1 := by
  let t := min 1 (1/K)
  have ht : 0 < t := by unfold t; positivity
  have hi : t ≤ 1 := min_le_left _ _
  have hu : t*K ≤ 1 := (le_div_iff₀ h).mp (min_le_right _ _)
  exact ⟨t,ht,by nlinarith [mul_le_mul_of_nonneg_right hu ht.le]⟩

theorem Centered.wide (h : Centered α) : Tendsto (severity α) high atTop := by
  refine tendsto_atTop.2 fun K => ?_
  let L := max 1 K
  have hl : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨t,ht,hu⟩ := shrink (show 0 < 32*L by positivity)
  have hh := large.const_mul_atTop ht
  have he : Tendsto (fun r : ℚ => ⌈t*r.den⌉₊) high atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [hh.eventually (eventually_ge_atTop (n:ℝ))] with r hr
    exact Nat.cast_le (α:=ℝ) |>.mp (hr.trans (Nat.le_ceil _))
  have hj := (h (t/2) (by positivity)).comp he
  have hk := (h (t/4) (by positivity)).comp he
  filter_upwards [hh.eventually (eventually_ge_atTop (1:ℝ)),
    hj.eventually (lt_mem_nhds (by linarith : 3*t/8 < t/2)),
    hk.eventually (gt_mem_nhds (by linarith : t/4 < 3*t/8))] with r hr ha hb
  by_contra! hno
  have hL := hno.le.trans (le_max_right 1 K)
  have ht' := Nat.ceil_lt_add_one (zero_le_one.trans hr)
  have hn : (⌈t*r.den⌉₊:ℝ) ≤ 2*t*r.den := by linarith
  have hw : |α-(r:ℝ)| * (⌈t*r.den⌉₊:ℝ)^3 ≤ t/4 := by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 3) (abs_nonneg _)).trans ?_
    have hi := mul_le_mul_of_nonneg_left hL (show 0 ≤ t^3 by positivity)
    change t^3*severity α r ≤ t^3*L at hi
    unfold severity at hi
    linarith only [hi,mul_le_mul_of_nonneg_left hu ht.le]
  exact (lt_trans hb ha).ne (equal_counts ht (Nat.le_ceil _) hw).symm

theorem Centered.necessary (h : Centered α) : Regular α := by
  intro K hK
  obtain ⟨t,ht,hu⟩ := shrink (show 0 < (216*96)*K by positivity)
  let s := t/96
  let G := 256*(1/t)^2*fixed
  have hs : 0 < s := by unfold s; positivity
  have hh := (h s hs).comp (chosen_large ht)
  filter_upwards [h.wide.eventually (eventually_gt_atTop (K*G^3)),at_scale ht α s,
    hh.eventually (gt_mem_nhds (by unfold s; linarith : s < t/48))] with r hr ha hb
  rcases le_total (g r.den) G with hi|hi
  · exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gnn _) hi 3) hK.le) hr
  by_contra! hno
  apply (ha (small_bound (by positivity : 0 < 1/t) hi) _).not_gt hb
  refine (mul_le_mul_of_nonneg_left hno (by positivity : 0 ≤ 216*t^3)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (gnn _) _)
  unfold s
  linarith only [mul_le_mul_of_nonneg_left hu ht.le]

end Endpoint

end BeyondBox.Pairs
