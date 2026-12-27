module

public import BeyondBox.DivisorPoisson.Model
public import BeyondBox.DivisorPoisson.Occupancy
public import BeyondBox.DivisorPoisson.Rates

/-!
# A finite decomposition by deficient Poisson blocks
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open MeasureTheory Real DivisorProfile

namespace Rates

variable {r J : ℕ} {b C : ℝ} (p : Rates r b C) (P : Blocks J)

def active (J : ℕ) : Finset (Fin J) := univ.filter (fun j => J ≤ (p.m+24)*j.val)

theorem mem_active (j : Fin J) : j ∈ p.active J ↔ J ≤ (p.m+24)*j.val :=
  by simp [active]

theorem inactive_card (hJ : p.m+24 ≤ J) :
    ((univ \ p.active J).card * (p.m+24)) ≤ 2*J := by
  have h : (univ \ p.active J).card ≤ J/(p.m+24)+1 := by
    rw [← card_range (J/(p.m+24)+1)]
    refine card_le_card_of_injOn Fin.val ?_ (Fin.val_injective.injOn)
    intro j hj
    have hj' : (p.m+24)*j.val < J :=
      lt_of_not_ge (fun h => (mem_sdiff.mp hj).2 ((p.mem_active j).2 h))
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr
      (by rw [mul_comm]; exact hj'.le)))
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [add_mul, one_mul]
  have hh := Nat.div_mul_le_self J (p.m+24)
  omega

def cell (s : Finset (Fin J)) (j : Fin J) : Set (BlockSpace (P j)) :=
  if j ∈ s then (enough p.d)ᶜ else if j ∈ p.active J then enough p.d else Set.univ

def pattern (s : Finset (Fin J)) : Set (Space P) := Set.univ.pi (p.cell P s)

theorem pattern_cover (v : Space P) : ∃ s ∈ (p.active J).powerset, v ∈ p.pattern P s := by
  let s := (p.active J).filter fun j => v j ∉ enough p.d
  refine ⟨s, mem_powerset.mpr (filter_subset _ _), ?_⟩
  intro j _
  simp only [cell, s, mem_filter]
  by_cases h : j ∈ p.active J <;> by_cases hv : v j ∈ enough p.d <;> simp [h,hv]

theorem pattern_mass (s : Finset (Fin J)) :
    (independent P).real (p.pattern P s) =
      ∏ j, (counts (rate (P j))).real (p.cell P s j) := by
  rw [independent, pattern, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

theorem pattern_rare (hH : ∀ j ∈ p.active J, p.B-C ≤ harmonic (P j))
    (s : Finset (Fin J)) (hs : s ⊆ p.active J) (h : J ≤ s.card * (p.m + 24)) :
    (independent P).real (p.pattern P s) ≤ exp (-2 * (J:ℝ)) := by
  let t := exp (-2 * (p.m + 24 : ℝ))
  have hle (j : Fin J) (_ : j ∈ univ) :
      (counts (rate (P j))).real (p.cell P s j) ≤ if j ∈ s then t else 1 := by
    split
    · rename_i hj
      rw [cell, ite_eq_left hj]
      refine (low_occupancy _ _ p.hz p.hz').trans (exp_le_exp.mpr ?_)
      rw [rate_total]
      have hh := mul_le_mul_of_nonpos_right (hH j (hs hj)) (sub_nonpos.mpr p.hz')
      linarith [p.low]
    · exact measureReal_le_one
  rw [p.pattern_mass P s]
  refine (prod_le_prod₀ (fun _ _ => measureReal_nonneg) hle).trans ?_
  rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_const]
  unfold t
  rw [← exp_natCast_mul, exp_le_exp]
  have hh : (J:ℝ) ≤ (s.card:ℝ) * (p.m+24 : ℝ) := by exact_mod_cast h
  linarith

end Rates

end BeyondBox.DivisorPoisson
