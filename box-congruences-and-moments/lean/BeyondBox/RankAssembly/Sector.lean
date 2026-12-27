module

public import BeyondBox.RankAssembly.Area
public import BeyondBox.RankGrid.Shapes
public import BeyondBox.RankSlack.Geometry

/-!
# A positive angular sector from the real sign condition
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Polynomial BeyondBox.RankGrid BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.RankAssembly


open scoped ENNReal

variable {n : ℕ} {positive : Bool} {D : ℝ}

theorem rho_pos {z : RealPair} (h : z ≠ 0) : 0 < rho z := by
  by_contra! hn
  have hx := abs_le.mp ((coor z).1.trans hn)
  have hy := abs_le.mp ((coor z).2.trans hn)
  exact h (Prod.ext (by change z.1 = 0; linarith) (by change z.2 = 0; linarith))

theorem real_annulus {F : RealPair → ℝ} (h : RegularForm F n) (hn : 6 ≤ n)
    (hpos : positive = true → ∃ z, 0 < F z) (hD : 0 < D) :
    ∃ a : ℝ, 0 < a ∧ ∃ V : Set RealPair, IsOpen V ∧ V.Nonempty ∧
      ∀ x ∈ V, a ≤ rho x ∧ rho x ≤ D ∧ x ∈ RankSlack.chosen F positive := by
  have hf := RankSlack.full_pos h hn hpos
  obtain ⟨z,hz⟩ := nonempty_of_measureReal_ne_zero hf.ne'
  have hn' : n ≠ 0 := by omega
  have hw : z ≠ 0 := by
    intro he
    have hv := h.homogeneous 0 z
    rw [zero_smul, zero_pow hn', zero_mul] at hv
    exact (abs_pos.mp hz.1) (he ▸ hv)
  have hp := rho_pos hw
  let r := min (1/2) (D / (2*rho z))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hu : r * rho z < D := by
    have hb := (le_div_iff₀ (by positivity : 0 < 2*rho z)).mp
      (show r ≤ D / (2*rho z) from min_le_right _ _)
    linarith
  have ha : 0 < rho (r • z) := by rw [rho_scale hr.le]; positivity
  let a := rho (r • z)/2
  let V : Set RealPair := {x | a < rho x ∧ rho x < D ∧ 0 < |F x| ∧ |F x| < 1 ∧
    (positive = true → 0 < F x)}
  have hc : Continuous rho := by unfold rho; fun_prop
  have hm : IsOpen {x | positive = true → 0 < F x} := by
    cases positive
    · simp
    · simpa using (isOpen_lt continuous_const h.continuous : IsOpen {x | 0 < F x})
  have ho : IsOpen V := (isOpen_lt continuous_const hc).inter
    ((isOpen_lt hc continuous_const).inter ((isOpen_lt continuous_const h.continuous.abs).inter
      ((isOpen_lt h.continuous.abs continuous_const).inter hm)))
  refine ⟨a,half_pos ha,V,ho,⟨r • z,half_lt_self ha,?_,?_,?_,?_⟩,?_⟩
  · rwa [rho_scale hr.le]
  · rw [h.homogeneous,abs_mul,abs_of_pos (pow_pos hr _)]
    exact mul_pos (pow_pos hr _) hz.1
  · rw [h.homogeneous,abs_mul,abs_of_pos (pow_pos hr _)]
    exact (mul_le_of_le_one_right (pow_pos hr _).le hz.2.1).trans_lt
      (pow_lt_one₀ hr.le hr' hn')
  · intro he
    rw [h.homogeneous]
    exact mul_pos (pow_pos hr _) (hz.2.2 he)
  · exact fun _ hx => ⟨hx.1.le,hx.2.1.le,hx.2.2.1,hx.2.2.2.1.le,hx.2.2.2.2⟩

variable {A : Type} [MeasurableSpace A] {σ : Measure A}
    {G : Angular σ} {f : ℤ[X]} {critical : Prop} {Z : ℕ → A → ℝ}

theorem sector_exists (C : Ceiling G f n positive critical D Z)
    (h : RegularForm (realForm f n) n) (hn : 6 ≤ n)
    (hpos : positive = true → ∃ z, 0 < realForm f n z) (hD : 0 < D) :
    Nonempty (Sector σ Z) := by
  obtain ⟨a,ha,V,ho,hv,hs⟩ := real_annulus h hn hpos hD
  let T := ⋂ t : ℕ, {u | a ≤ Z (t+1) u}
  have hm : MeasurableSet T :=
    MeasurableSet.iInter fun t => measurableSet_le measurable_const (C.meas (t+1))
  let S := {p : RealPair | p ≠ 0 ∧ G.angle p ∈ T ∧ rho p ≤ D}
  have hsub : V ⊆ S := by
    intro p hp
    obtain ⟨hlo,hhi,hf,hb,hp'⟩ := hs p hp
    have hnz : p ≠ 0 := by
      intro he
      have hu := ha.trans_le hlo
      simp [he,rho] at hu
    refine ⟨hnz, mem_iInter.mpr fun t => ?_, hhi⟩
    refine hlo.trans ((C.test (t+1) (by omega) p hnz hhi).mpr
      ⟨abs_pos.mp hf,hp',fun _ => hb.trans ?_⟩)
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ t+1 by omega))
  have hfin : volume S ≠ ∞ := by
    have hsq : S ⊆ squareBox D := fun p hp => mem_squareBox.mpr
      ⟨(coor p).1.trans hp.2.2,(coor p).2.trans hp.2.2⟩
    apply ne_top_of_le_ne_top _ (measure_mono hsq)
    rw [squareBox_measure hD.le]
    exact ENNReal.ofReal_ne_top
  have hp : 0 < volume.real S :=
    ENNReal.toReal_pos ((ho.measure_pos volume hv).trans_le (measure_mono hsub)).ne' hfin
  have he : volume.real S = ∫ _ in T, D^2/2 ∂σ :=
    G.polar T hm (fun _ => D) measurable_const D (fun _ => ⟨hD.le,le_rfl⟩)
  rw [he,setIntegral_const,smul_eq_mul] at hp
  refine ⟨⟨T,hm,pos_of_mul_pos_left hp (by positivity),a,ha,?_⟩⟩
  rintro (_|t) ht u hu
  · omega
  exact mem_iInter.mp hu t

end BeyondBox.RankAssembly
