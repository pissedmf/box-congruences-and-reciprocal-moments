module

public import BeyondBox.MarkedComparison.Delete
public import BeyondBox.MarkedComparison.Moment

/-!
# A reciprocal-sum bound independent of the number of bands
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Separated

variable {P : ι → Finset ℕ} (h : Separated P)

include h in
theorem product_injective :
    Set.InjOn (fun p : ι → ℕ => ∏ i, p i) (Fintype.piFinset P) := by
  intro p hp q hq he
  funext i
  have hi := Fintype.mem_piFinset.mp hp i
  have hd : p i ∣ ∏ j, q j := by
    change ∏ j, p j = ∏ j, q j at he
    rw [← he]
    exact dvd_prod_of_mem p (mem_univ i)
  obtain ⟨j,hj⟩ := (h.prime_in_prod hq (h.prime i _ hi)).mp hd
  by_cases e : j = i
  · rwa [e] at hj
  · exact (disjoint_left.mp (h.disjoint j i e) (Fintype.mem_piFinset.mp hq j)
      (hj ▸ hi)).elim

include h in
theorem reciprocal_le {X : ℕ} (hX : ∀ p ∈ Fintype.piFinset P, (∏ i, p i) ≤ X) :
    ∏ i, ∑ q ∈ P i, (q : ℝ)⁻¹ ≤ 1 + Real.log X := by
  let f (p : ι → ℕ) := ∏ i, p i
  have hs : (Fintype.piFinset P).image f ⊆ Icc 1 X := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    have hp' : 0 < f p := prod_pos fun i _ => (h.prime i _ (Fintype.mem_piFinset.mp hp i)).pos
    exact mem_Icc.mpr ⟨hp',hX p hp⟩
  calc
    _ = ∑ m ∈ (Fintype.piFinset P).image f, (m : ℝ)⁻¹ := by
      rw [sum_image h.product_injective]
      exact (reciprocal_factors P).symm
    _ ≤ ∑ m ∈ Icc 1 X, (m : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
    _ ≤ _ := by simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log X

omit [Fintype ι] [DecidableEq ι] in
theorem restrict_some {S : Option ι → Finset ℕ} (hS : Separated S) :
    Separated (fun i => S (some i)) :=
  ⟨fun i => hS.prime (some i), fun i j he =>
    hS.disjoint (some i) (some j) (fun e => he (Option.some.inj e))⟩

end Separated

end BeyondBox.MarkedComparison
