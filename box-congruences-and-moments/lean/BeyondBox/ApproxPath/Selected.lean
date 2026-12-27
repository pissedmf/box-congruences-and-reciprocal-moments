module

public import BeyondBox.ApproxPath.Family
public import BeyondBox.ApproxPath.Truelsen
public import BeyondBox.DigitPath.Shared
public import BeyondBox.DigitPath.Fraction

/-!
# A single selected path and a family of full dimension
-/

@[expose] public section

noncomputable section

open Finset Filter Real MeasureTheory BeyondBox.DigitPath BeyondBox.MultiplierMoment
open scoped Classical

namespace BeyondBox.ApproxPath

def pathSet (A : Law) (D : SeriesData) : Set ℝ :=
  {α | ∃ f : ℕ → ℕ, A.Valid f ∧ {i | Hit f (D.ticket i)}.Finite ∧ α = value f}

/-- The algorithm uses rational cylinder masses and a finite table of tests at each depth. -/
def selected (A : Law) (D : SeriesData) := A.select D.ticket D.trunc

def fullSet (b : Ceiling) := pathSet b.law (fullData b)

def fixedSet := pathSet Four.law fixedData

variable {A : Law} {D : SeriesData} {α σ : ℝ} {b : Ceiling}

theorem selected_mem (h : D.Priced A) : value (selected A D) ∈ pathSet A D :=
  ⟨selected A D,A.select_valid _ _,(D.tail h).finite,rfl⟩

theorem selected_approx (A : Law) (D : SeriesData) (n : ℕ) :
    |value (selected A D)-(rat (selected A D) (n+1):ℝ)| ≤ (1/2:ℝ)^n :=
  (A.select_valid D.ticket D.trunc).precision n

theorem pathSet_dim (h : D.Priced A) {ξ K : ℝ} (hd : A.Density ξ K)
    (hp : 0 < ξ) (hu : ξ ≤ 1) (hK : 1 ≤ K) :
    ENNReal.ofReal ξ ≤ dimH (pathSet A D) :=
  (D.tail h).dimension hd hp hu hK (fun f hf hh => ⟨f,hf,hh,rfl⟩)

theorem full_dimension (b : Ceiling) : dimH (fullSet b) = 1 := by
  have hu : dimH (fullSet b) ≤ 1 :=
    (dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ
  apply le_antisymm hu
  by_contra! hh
  have hD : dimH (fullSet b) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hu
  let d := (dimH (fullSet b)).toReal
  have hlt : d < 1 := by
    simpa [d] using (ENNReal.toReal_lt_toReal hD ENNReal.one_ne_top).mpr hh
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(1-d))
  have hc : (1:ℝ) ≤ b.cost k := by exact_mod_cast b.cost_pos k
  obtain ⟨hp,hk'⟩ := Ceiling.dim_range k
  have hm : ENNReal.ofReal (Ceiling.dim k) ≤ dimH (fullSet b) :=
    pathSet_dim (full_priced b) (b.density k) hp hk' hc
  have hd : Ceiling.dim k ≤ d := by
    simpa only [ENNReal.toReal_ofReal hp.le] using ENNReal.toReal_mono hD hm
  unfold Ceiling.dim at hd
  have hlo : 1/(4*((k:ℝ)+4)) < 1-d := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by linarith)] at hk
    linarith
  linarith

theorem fixed_dimension : ENNReal.ofReal 0.78 ≤ dimH fixedSet :=
  pathSet_dim fixed_priced fixed_density (by norm_num) (by norm_num) (by norm_num)

theorem full_pass (hb : BiasBound) (hv : VarBound) (k : ℕ)
    (ha : α ∈ fullSet b) (j : ℤ) (hj : j ≠ 0) :
    Passes (fullProfile k) α (1/((k:ℝ)+4)) j := by
  obtain ⟨f,hf,h,rfl⟩ := ha
  let n := Nat.pair k j.natAbs
  have hk : n.unpair.1 = k := by simp [n]
  have ht : n.unpair.2 = j.natAbs := by simp [n]
  have hj' : j ∈ integers ((fullData b).tests n).T := by
    change j ∈ Icc (-((n.unpair.2+4:ℕ):ℤ)) ((n.unpair.2+4:ℕ):ℤ)
    rw [ht,mem_Icc]
    omega
  filter_upwards [(fullData b).pass hf h hb hv n] with q hh
  intro a ha
  have h₁ : ((fullData b).tests n).recipe.p = fullProfile k := by
    change fullProfile n.unpair.1 = _
    rw [hk]
  have h₂ : ((fullData b).tests n).radius q = (q:ℝ)^(-2+1/((k:ℝ)+4)) := by
    change (q:ℝ)^(-(fullScheme n).exponent) = _
    rw [full_exponent,hk,neg_sub]
    congr 1
    ring
  rw [← h₁]
  exact hh _ hj' hj a (by rwa [h₂])

theorem fixed_pass (hb : BiasBound) (hv : VarBound) (ha : α ∈ fixedSet) :
    Six fourProfile α 0.005 := by
  obtain ⟨f,hf,h,rfl⟩ := ha
  intro j hj
  obtain ⟨hj',h₁⟩ := sign_info hj
  have ht : j ∈ integers (fixedData.tests 0).T := by
    change j ∈ Icc (-4:ℤ) 4
    rw [mem_Icc]
    omega
  filter_upwards [fixedData.pass hf h hb hv 0] with q hh
  intro a ha
  refine hh j ht hj' a ?_
  have he : (fixedData.tests 0).radius q = (q:ℝ)^(-2+(0.005:ℝ)) := by
    change (q:ℝ)^(-(fixedScheme.exponent)) = _
    norm_num [Scheme.exponent,fixedScheme]
  rwa [he]

end BeyondBox.ApproxPath
