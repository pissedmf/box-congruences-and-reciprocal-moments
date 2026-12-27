module

public import BeyondBox.DigitPath.Budget
public import BeyondBox.DigitPath.Dimension

/-!
# Almost every address passes all but finitely many tests
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


open MeasureTheory
open scoped Topology ENNReal

namespace Law

variable {ι : Type*} [Countable ι] {A : Law} {T : ι → Ticket} {trunc : ℕ → Finset ι}
    {s K : ℝ} {S : Set ℝ}

theorem Tail.estimate (ht : A.Tail T trunc) (n : ℕ) :
    volume {x ∈ root.room | ¬ {i | Hit (A.path x) (T i)}.Finite} ≤
      ENNReal.ofReal ((1/2:ℝ)^n) := by
  let U (i : ι) := if i ∈ trunc n then ∅ else A.zone (T i) root
  have hu : {x ∈ root.room | ¬ {i | Hit (A.path x) (T i)}.Finite} ⊆ ⋃ i, U i := by
    rintro x ⟨hx,he⟩
    by_contra hn
    apply he
    refine (trunc n).finite_toSet.subset (fun i hi => ?_)
    by_contra hh
    exact hn (Set.mem_iUnion.mpr ⟨i,by rw [show U i = A.zone (T i) root from ite_eq_right hh]; exact ⟨hx,hi⟩⟩)
  refine (measure_mono hu).trans ((measure_iUnion_le U).trans ?_)
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  have he : ∑ i ∈ F, volume (U i) = ∑ i ∈ F \ trunc n, ENNReal.ofReal (A.Cost (T i):ℝ) := by
    rw [sdiff_eq_filter,Finset.sum_filter]
    refine sum_congr rfl ?_
    intro i _
    by_cases hi : i ∈ trunc n
    · simp [U,hi]
    simp only [U,ite_eq_right hi,ite_eq_left hi,← (A.expected (T i)).2,Measure.real_def,
      ENNReal.ofReal_toReal (A.zone_finite _ _)]
  rw [he,← ENNReal.ofReal_sum_of_nonneg (fun i _ => by exact_mod_cast A.cost_nonneg (T i))]
  exact ENNReal.ofReal_le_ofReal (ht n _ sdiff_disjoint)

theorem Tail.almost (ht : A.Tail T trunc) :
    ∀ᵐ x ∂volume, x ∈ root.room → {i | Hit (A.path x) (T i)}.Finite := by
  rw [ae_iff]
  simp only [not_forall,exists_prop]
  let E := {x ∈ root.room | ¬ {i | Hit (A.path x) (T i)}.Finite}
  have hm : volume E ≠ ⊤ := ne_top_of_le_ne_top root.finite (measure_mono (fun _ hx => hx.1))
  have hv : (volume E).toReal ≤ 0 := by
    apply ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num))
    exact Eventually.of_forall fun n =>
      (ENNReal.toReal_le_of_le_ofReal (by positivity) (ht.estimate n))
  have hh : (volume E).toReal = 0 := le_antisymm hv ENNReal.toReal_nonneg
  change volume E = 0
  rw [← ENNReal.ofReal_toReal hm,hh,ENNReal.ofReal_zero]

theorem Tail.positive (ht : A.Tail T trunc)
    (good : ∀ f, A.Valid f → {i | Hit f (T i)}.Finite → value f ∈ S) :
    volume (A.addresses S) ≠ 0 := by
  intro hz
  have ha : ∀ᵐ x ∂volume, x ∉ A.addresses S := by
    rw [ae_iff]
    simpa using hz
  have hh : ∀ᵐ x ∂volume, x ∉ root.room := by
    filter_upwards [ht.almost,ha] with x hx hn
    intro hu
    exact hn ⟨hu,good _ (A.path_valid hu) (hx hu)⟩
  rw [ae_iff] at hh
  have hm : volume root.room = 0 := by simpa only [not_not,Set.ofPred_mem_eq] using hh
  simp [Node.room,root,Real.volume_Ico] at hm

theorem Tail.dimension (ht : A.Tail T trunc) (d : A.Density s K)
    (hs : 0 < s) (hs' : s ≤ 1) (hK : 1 ≤ K)
    (good : ∀ f, A.Valid f → {i | Hit f (T i)}.Finite → value f ∈ S) :
    ENNReal.ofReal s ≤ dimH S :=
  d.dimension hs hs' hK (ht.positive good)

end Law

end BeyondBox.DigitPath
