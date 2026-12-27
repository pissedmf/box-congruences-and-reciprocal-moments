module

public import BeyondBox.CrossModuli.Prime

/-!
# Uniform bounds for each dyadic weight
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.CrossModuli

open scoped Topology

variable {r : ℕ → ℕ} {L p : ℕ} {T c U : ℝ}

private theorem small_total (hT : 0 < T) (hu : T ≤ U) :
    total r L T ≤ (2 * ∑ n ∈ below L (2*U), value r n) * T := by
  let B := ∑ n ∈ below L (2*U), value r n
  have hb : 0 ≤ B := sum_nonneg fun _ _ => value_nonneg ..
  by_cases h : (dyad L T).Nonempty
  · obtain ⟨n,hn⟩ := h
    obtain ⟨h₁,_,h₂⟩ := mem_dyad.mp hn
    have hh : 1 ≤ (n:ℝ) := by exact_mod_cast h₁.pos
    have hs : dyad L T ⊆ below L (2*U) := by
      intro n hn
      obtain ⟨ha,_,hb⟩ := mem_dyad.mp hn
      exact mem_below.mpr ⟨ha,by linarith⟩
    have hk : total r L T ≤ B :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => value_nonneg ..)
    change _ ≤ (2 * B) * T
    linarith [mul_le_mul_of_nonneg_left (hh.trans h₂.le) hb]
  · rw [total,not_nonempty_iff_eq_empty.mp h,sum_empty]
    change 0 ≤ 2 * B * T
    positivity

structure RegularMean (r : ℕ → ℕ) (L : ℕ) (c U : ℝ) : Prop where
  positive : 0 < c
  start : 1 ≤ U
  lower : ∀ T : ℝ, U ≤ T → c*T ≤ total r L T
  upper : ∀ T : ℝ, U ≤ T → total r L T ≤ 4*c*T

theorem FrobenianMean.regular (h : FrobenianMean r) (L : ℕ) :
    ∃ c U : ℝ, RegularMean r L c U := by
  obtain ⟨c,hc,ht⟩ := h.dyadic L
  obtain ⟨U,hU⟩ := eventually_atTop.1 (((ht.eventually (lt_mem_nhds (by linarith : c/2 < c))).and
    (ht.eventually (gt_mem_nhds (by linarith : c < 2*c)))).and (eventually_ge_atTop (1:ℝ)))
  refine ⟨c/2,U,by positivity,(hU _ le_rfl).2,?_,?_⟩
  · intro T hT
    have hh := hU T hT
    exact ((lt_div_iff₀ (zero_lt_one.trans_le hh.2)).mp hh.1.1).le
  · intro T hT
    have hh := hU T hT
    linarith [(div_lt_iff₀ (zero_lt_one.trans_le hh.2)).mp hh.1.2]

theorem RegularMean.bounds (h : RegularMean r L c U) :
    ∃ D : ℝ, 16 ≤ D ∧ ∀ (p : ℕ) (T : ℝ), p.Prime → r p ≤ 4 → U ≤ T →
      divisible r L T p ≤ D/p * total r L T ∧
      (U ≤ T/p → divisible r L T p ≤ 16/p * total r L T) := by
  let B := 2 * ∑ n ∈ below L (2*U), value r n
  have hc := h.positive
  let D := max 16 (4*B/c)
  have hD : 16 ≤ D := le_max_left _ _
  have hB : 4*B ≤ D*c := (div_le_iff₀ hc).mp (le_max_right _ _)
  refine ⟨D,hD,?_⟩
  intro p T hp hr hT
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hT' := zero_lt_one.trans_le (h.start.trans hT)
  have h₀ : 0 < D := by linarith
  have he (hU : U ≤ T/p) : divisible r L T p ≤ 16/p * total r L T := by
    refine (divisible_le hp hr).trans ((mul_le_mul_of_nonneg_left (h.upper _ hU)
      (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.lower _ hT) (by positivity))
    exact le_of_eq (by ring)
  refine ⟨?_,he⟩
  rcases le_total U (T/p) with hu | hu
  · exact (he hu).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hD hp'.le) (total_nonneg ..))
  refine (divisible_le hp hr).trans ((mul_le_mul_of_nonneg_left
    (small_total (by positivity) hu) (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.lower _ hT) (by positivity))
  change 4 * (B * (T/p)) ≤ _
  calc
    _ = (4*B) * (T/p) := by ring
    _ ≤ (D*c) * (T/p) := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = _ := by ring

end BeyondBox.CrossModuli
