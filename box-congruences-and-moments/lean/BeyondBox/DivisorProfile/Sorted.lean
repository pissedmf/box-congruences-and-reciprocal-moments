module

public import BeyondBox.DivisorProfile.Transfer
public import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Prefixes in sorted prime-factor couplings
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Topology
open scoped Classical

namespace BeyondBox.DivisorProfile

section

/-- The prime factors are repeated with multiplicity and padded by ones. -/
structure SortedFactors (n : ℕ) (Q : ℕ → ℕ) : Prop where
  antitone : Antitone Q
  factors : ∀ i, Q i = 1 ∨ (Q i).Prime
  complete : ∀ᶠ m : ℕ in atTop, ∏ i ∈ range m, Q i = n

theorem SortedFactors.pos {n : ℕ} {Q : ℕ → ℕ} (hq : SortedFactors n Q) (i : ℕ) :
    0 < Q i := (hq.factors i).elim (fun h => h.symm ▸ Nat.one_pos) Nat.Prime.pos

theorem SortedFactors.prime {n : ℕ} {Q : ℕ → ℕ} (hq : SortedFactors n Q) {i : ℕ}
    (hi : Q (i+1) < Q i) : (Q i).Prime :=
  (hq.factors i).resolve_left (by have := hq.pos (i+1); omega)

theorem SortedFactors.coprime {n : ℕ} {Q : ℕ → ℕ} (hq : SortedFactors n Q) {i j : ℕ}
    (hi : Q (i+1) < Q i) (hij : i < j) : (Q i).Coprime (Q j) := by
  apply (hq.prime hi).coprime_iff_not_dvd.mpr
  exact fun h => (not_le_of_gt ((hq.antitone (show i+1 ≤ j from hij)).trans_lt hi)) (Nat.le_of_dvd (hq.pos j) h)

def weight (X : ℝ) (Q : ℕ → ℕ) (i : ℕ) := Real.log (Q i) / Real.log X

def Ready (V : ℕ → ℝ) (e z : ℝ) : Prop :=
  ∃ k : ℕ, 1 - ∑ i ∈ range k, V i ≤ e ∧ ∀ i < k, 3*z < V i - V (i+1)

def PrefixError (W V : ℕ → ℝ) (z : ℝ) : Prop :=
  ∀ k : ℕ, ∑ i ∈ range k, |W i - V i| ≤ z

theorem PrefixError.coord {W V : ℕ → ℝ} {z : ℝ} (h : PrefixError W V z) (i : ℕ) :
    |W i - V i| ≤ z :=
  (single_le_sum (f := fun j => |W j - V j|) (fun _ _ => abs_nonneg _)
    (mem_range.mpr (lt_add_one i))).trans (h (i+1))

theorem PrefixError.sum {W V : ℕ → ℝ} {z : ℝ} (h : PrefixError W V z) (k : ℕ) :
    ∑ i ∈ range k, V i - z ≤ ∑ i ∈ range k, W i := by
  have ht : (∑ i ∈ range k, V i) - ∑ i ∈ range k, W i ≤ z := by
    rw [← sum_sub_distrib]
    refine (sum_le_sum ?_).trans (h k)
    intro i _
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

theorem strict_prefix {n : ℕ} {Q : ℕ → ℕ} {V : ℕ → ℝ} {X z : ℝ}
    (hq : SortedFactors n Q) (hX : 1 < X) (hz : 0 < z)
    (he : PrefixError (weight X Q) V z) {i : ℕ} (hi : 3*z < V i - V (i+1)) :
    Q (i+1) < Q i := by
  have h : weight X Q (i+1) < weight X Q i := by
    linarith [(abs_le.mp (he.coord i)).1, (abs_le.mp (he.coord (i+1))).2]
  unfold weight at h
  rw [div_lt_div_iff_of_pos_right (Real.log_pos hX), Real.log_lt_log_iff
    (Nat.cast_pos.mpr (hq.pos _)) (Nat.cast_pos.mpr (hq.pos _))] at h
  exact_mod_cast h

theorem prefix_remainder {n : ℕ} {Q : ℕ → ℕ} {k : ℕ} {X : ℝ}
    (hq : SortedFactors n Q) (hX : 1 < X) (hn : (n:ℝ) ≤ X)
    (hstrict : ∀ i < k, Q (i+1) < Q i) :
    ∃ d : ℕ, 0 < d ∧ n = (∏ i ∈ range k, Q i)*d ∧
      (∏ i ∈ range k, Q i).Coprime d ∧
      Real.log d / Real.log X ≤ 1 - ∑ i ∈ range k, weight X Q i := by
  obtain ⟨m,hm,hmk⟩ := (hq.complete.and (eventually_ge_atTop k)).exists
  let d := ∏ i ∈ Ico k m, Q i
  have hd : 0 < d := prod_pos fun i _ => hq.pos i
  have hq' : 0 < ∏ i ∈ range k, Q i := prod_pos fun i _ => hq.pos i
  have he : n = (∏ i ∈ range k, Q i)*d :=
    hm.symm.trans (prod_range_mul_prod_Ico Q hmk).symm
  refine ⟨d,hd,he,?_,?_⟩
  · apply Nat.coprime_prod_left_iff.mpr
    intro i hi
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    exact hq.coprime (hstrict _ (mem_range.mp hi)) ((mem_range.mp hi).trans_le (mem_Ico.mp hj).1)
  · have hn' : 0 < n := he.symm ▸ Nat.mul_pos hq' hd
    have h := Real.log_le_log (Nat.cast_pos.mpr hn') hn
    rw [he, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Nat.cast_prod,
      Real.log_prod (fun i _ => (Nat.cast_pos.mpr (hq.pos i) : 0 < (Q i : ℝ)).ne')] at h
    unfold weight
    rw [← sum_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ (Real.log_pos hX)]
    linarith

end

/-! ## High-probability separation of the leading coordinates -/

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem risk_eventually_exists {p : ℕ → Ω → Prop} (hp : ∀ j, MeasurableSet {ω | p j ω})
    (hmono : ∀ i j : ℕ, i ≤ j → ∀ ω, p i ω → p j ω)
    (ha : ∀ᵐ ω ∂μ, ∃ j, p j ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ j, Risk μ δ (p j) := by
  let A (j : ℕ) := {ω | p j ω}
  have hm : Monotone A := fun i j hij ω => hmono i j hij ω
  have hu : (⋃ j, A j) =ᵐ[μ] Set.univ := by
    filter_upwards [ha] with ω hω
    exact iff_of_true (Set.mem_iUnion.mpr hω) trivial
  have ht := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop (μ := μ) hm)
  change Tendsto (fun n => μ.real (A n)) atTop (𝓝 (μ.real (⋃ j, A j))) at ht
  rw [measureReal_congr hu, probReal_univ] at ht
  obtain ⟨j,hj⟩ := (ht.eventually (lt_mem_nhds (sub_lt_self 1 hδ))).exists
  refine ⟨j, ?_⟩
  change μ.real ((A j)ᶜ) ≤ δ
  have hsum := measureReal_add_measureReal_compl (μ := μ) (hp j)
  rw [probReal_univ] at hsum
  change μ.real (A j) + μ.real ((A j)ᶜ) = 1 at hsum
  linarith

theorem Ready.measure {V : Ω → ℕ → ℝ} (hm : ∀ i, Measurable (fun ω => V ω i))
    (e z : ℝ) : MeasurableSet {ω | Ready (V ω) e z} := by
  simp only [Ready, Set.ofPred_exists, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ ?_
  · exact measurableSet_le (measurable_const.sub (Finset.measurable_fun_sum _
      (fun i _ => hm i))) measurable_const
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const ((hm i).sub (hm (i+1)))

def sepScale (j : ℕ) : ℝ := ((j:ℝ)+1)⁻¹

theorem sepScale_pos (j : ℕ) : 0 < sepScale j := by unfold sepScale; positivity

theorem sepScale_zero : Tendsto sepScale atTop (𝓝 0) :=
  by
    have ht : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    exact ht.inv_tendsto_atTop

theorem ready_exists {V : ℕ → ℝ} (hs : HasSum V 1) (hd : StrictAnti V)
    {e : ℝ} (he : 0 < e) : ∃ j, Ready V e (sepScale j) := by
  obtain ⟨k,hk⟩ := (hs.tendsto_sum_nat.eventually (lt_mem_nhds (sub_lt_self 1 he))).exists
  have ht : ∀ᶠ j in atTop, ∀ i ∈ range k, 3*sepScale j < V i - V (i+1) := by
    apply (eventually_all_finset (range k)).mpr
    intro i _
    have h₀ := sepScale_zero.const_mul 3
    rw [mul_zero] at h₀
    exact h₀.eventually (gt_mem_nhds (sub_pos.mpr (hd (Nat.lt_succ_self i))))
  obtain ⟨j,hj⟩ := ht.exists
  exact ⟨j,k,by linarith,fun i hi => hj i (mem_range.mpr hi)⟩

theorem ready_risk {V : Ω → ℕ → ℝ} (hm : ∀ i, Measurable (fun ω => V ω i))
    (hs : ∀ᵐ ω ∂μ, HasSum (V ω) 1 ∧ StrictAnti (V ω))
    {e d : ℝ} (he : 0 < e) (hd : 0 < d) :
    ∃ z, 0 < z ∧ z ≤ e ∧ Risk μ d (fun ω => Ready (V ω) e z) := by
  have hmono : ∀ i j, i ≤ j → ∀ ω, Ready (V ω) e (sepScale i) →
      Ready (V ω) e (sepScale j) := by
    rintro i j hij ω ⟨k,hk,hg⟩
    have he' : sepScale j ≤ sepScale i := by unfold sepScale; gcongr
    exact ⟨k,hk, fun w hw => lt_of_le_of_lt (by gcongr) (hg w hw)⟩
  obtain ⟨j,hj⟩ := risk_eventually_exists (fun j => Ready.measure hm e (sepScale j)) hmono
    (hs.mono fun _ h => ready_exists h.1 h.2 he) hd
  obtain ⟨m,hmj,hme⟩ := ((eventually_ge_atTop j).and
    (sepScale_zero.eventually_le_const he)).exists
  exact ⟨sepScale m, sepScale_pos _, hme, hj.mono (hmono j m hmj)⟩

end

end BeyondBox.DivisorProfile
