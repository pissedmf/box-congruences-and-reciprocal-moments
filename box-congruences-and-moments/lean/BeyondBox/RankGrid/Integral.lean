module

public import BeyondBox.RankGrid.Membership

/-!
# Integrating the test over products of sectors and exact local strata
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter MeasureTheory BeyondBox.TwistParameters BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.RankGrid

variable {A U J I : Type} [MeasurableSpace A] [MeasurableSpace U] [Fintype I]
  [Fintype J] [Nonempty J] {f : ℤ[X]} {n : ℕ} {positive : Bool}
  {hn : 6 ≤ n} {p : Density f n positive} {D : Degrees J I}
  {accepted : ℝ → Finset (Params f n positive)}
  {points : Params f n positive → J → I → ℝ} {c β : ℝ}
  {B : Binding (A × U) (base hn p) D accepted points c β}
  {S : Binding.Samples B} {ν : Measure U} {R : Local ν}
  {σ : Measure A} {limit : ℕ → A → ℝ}

  {L : ℝ} {q m k t : ℕ} [NeZero q]

namespace Presentation

variable (P : Presentation R S σ limit)

def tile (L : ℝ) (i : ℕ × Residue q) : Set (A × U) :=
  P.G.sector L i.1 ×ˢ R.cyl q i.2

omit [Fintype I] [Fintype J] [Nonempty J] in
theorem measurable_tile (hL : 1 ≤ L) (i : ℕ × Residue q) :
    MeasurableSet (P.tile L i) :=
  (P.G.measurable L hL _).prod (R.meas q (NeZero.pos q) _)

variable [IsFiniteMeasure ν]

omit [Fintype I] [Fintype J] [Nonempty J] in
theorem tile_sum (hL : 1 ≤ L) (hp : 0 < m*k) (hs : (m*k)^2 ∣ q)
    (F : A × U → ℝ) (x : A × U) (hx : x.2 ∈ (R.profile f n).stratum t) :
    ∑ i ∈ P.labels L q m k, (P.tile L i).indicator F x =
      if m*k ∣ t then F x else 0 := by
  let j := (P.G.label L x.1, R.code q x.2)
  have he (i : ℕ × Residue q) : x ∈ P.tile L i ↔ j = i :=
    ⟨fun h => Prod.ext h.1 h.2,by rintro rfl; exact ⟨rfl,rfl⟩⟩
  have hj : j ∈ P.labels L q m k ↔ m*k ∣ t := by
    rw [labels,mem_product,and_iff_right (P.G.cover L hL _)]
    exact (R.test_class hp hs x.2).symm.trans ((R.profile f n).test_iff hx)
  by_cases h : m*k ∣ t
  · rw [ite_eq_left h,sum_eq_single_of_mem j (hj.mpr h),Set.indicator_of_mem ((he j).mpr rfl)]
    exact fun i _ hi => Set.indicator_of_notMem (mt (he i).mp (Ne.symm hi)) _
  rw [ite_eq_right h]
  refine sum_eq_zero fun i hi => Set.indicator_of_notMem ?_ _
  exact fun hxi => h (hj.mp ((he i).mp hxi ▸ hi))

variable [IsFiniteMeasure σ]

def integrand (S : Binding.Samples B) (limit : ℕ → A → ℝ) (L : ℝ) (b : Bool) (m : ℕ)
    (x : A × U) := Polar.slice (S.bracket L b x) (limit m x.1)

omit [IsFiniteMeasure ν] [IsFiniteMeasure σ] in
include P in
theorem integrable (hL : 1 ≤ L) (b : Bool) (m : ℕ) (μ : Measure (A × U)) [IsFiniteMeasure μ] :
    Integrable (integrand S limit L b m) μ := by
  refine (integrable_const (S.disk^2/2)).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · apply Measurable.aestronglyMeasurable
    have hm := P.bracket_measurable hL b
    have hz : Measurable (fun x : A × U => limit m x.1) := (P.ceiling.meas m).comp measurable_fst
    unfold integrand Polar.slice
    exact ((hm.min hz).pow_const 2).div_const 2
  · rw [Real.norm_eq_abs]
    exact Polar.slice_bound (S.bounds hL b x).1 (S.bounds hL b x).2 (P.ceiling.nonneg _ _)

theorem integral_tile (hL : 1 ≤ L) (hm : localMod P.bad L ∣ q) (b : Bool) (hp : 0 < m)
    (i : ℕ × Residue q) (hi : i.1 ∈ P.G.sectors L) (t : ℕ) :
    ∫ x, (P.tile L i).indicator (integrand S limit L b m) x ∂σ.prod (R.stratum f n t) =
      volume.real (P.patch L b q m i) * R.mass f n q i.2 t := by
  let : IsFiniteMeasure (R.stratum f n t) := by
    unfold Local.stratum RankStrata.Profile.restrict
    infer_instance
  let g (a : A) := Polar.slice (P.radius L b q i) (limit m a)
  rw [integral_indicator (P.measurable_tile hL i)]
  refine (setIntegral_congr_fun (P.measurable_tile hL i)
    (g:=fun x => g x.1) ?_).trans ?_
  · intro x hx
    unfold integrand g
    rw [← P.bracket hL b hm (i:=i) (a:=x.1) (u:=x.2) hx.1 hx.2,Prod.mk.eta]
  · rw [tile,← Measure.prod_restrict,integral_fun_fst g,smul_eq_mul,
      measureReal_restrict_apply_univ,mul_comm,patch,
      area P.ceiling hL hi hp (P.radius_bounds hL b i).1 (P.radius_bounds hL b i).2]
    rfl

theorem disintegrate (M : Binding.Model S) (hμ : ∀ t, M.μ t = σ.prod (R.stratum f n t))
    (hZ : ∀ t x, M.Z t x = limit t x.1)
    (hL : 1 ≤ L) (hm : localMod P.bad L ∣ q) (b : Bool)
    (hp : 0 < m*k) (hs : (m*k)^2 ∣ q) (t : ℕ) :
    (if m*k ∣ t then M.volume L b m t else 0) =
      ∑ i ∈ P.labels L q m k, volume.real (P.patch L b q m i) * R.mass f n q i.2 t := by
  let : IsFiniteMeasure (R.stratum f n t) := by
    unfold Local.stratum RankStrata.Profile.restrict
    infer_instance
  let μ := σ.prod (R.stratum f n t)
  let F := integrand S limit L b m
  have hI (i : ℕ × Residue q) (_ : i ∈ P.labels L q m k) :
      Integrable ((P.tile L i).indicator F) μ :=
    (P.integrable hL b m μ).indicator (P.measurable_tile hL i)
  have ha : ∀ᵐ x ∂μ, x.2 ∈ (R.profile f n).stratum t :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem ((R.profile f n).stratum_measurable t))
  have he : M.volume L b m t = ∫ x, F x ∂μ := by
    simp only [Binding.Model.volume,hμ,hZ]
    rfl
  have hF : (if m*k ∣ t then M.volume L b m t else 0) =
      ∫ x, (if m*k ∣ t then F x else 0) ∂μ := by
    rw [he]
    by_cases ht : m*k ∣ t <;> simp [ht]
  rw [hF]
  refine (integral_congr_ae (ha.mono fun x hx => (P.tile_sum hL hp hs F x hx).symm)).trans ?_
  rw [integral_finsetSum _ hI]
  exact sum_congr rfl fun i hi =>
    P.integral_tile hL hm b (Nat.pos_of_mul_pos_right hp) i (mem_product.mp hi).1 t

end Presentation

end BeyondBox.RankGrid
