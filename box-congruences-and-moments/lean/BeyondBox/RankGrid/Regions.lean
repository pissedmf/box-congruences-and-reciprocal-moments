module

public import BeyondBox.RankGrid.Presentation

/-!
# Dilation, real boxes and the finite integer windows
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter MeasureTheory BeyondBox.TwistParameters BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.RankGrid

open scoped Pointwise

def scale (β X : ℝ) := X^(β/2)

variable {β X T P R : ℝ} {f : ℤ[X]} {n : ℕ} {positive : Bool}
  {critical : Prop} {lo hi : RealPair} {s : ℝ}

theorem scale_pos (β : ℝ) (hX : 0 < X) : 0 < scale β X := Real.rpow_pos_of_pos hX _

theorem scale_squared (β : ℝ) (hX : 0 < X) : (scale β X)^2 = X^β := by
  unfold scale
  rw [← Real.rpow_mul_natCast hX.le]
  norm_num

theorem scale_pow (hX : 0 < X) (h : β*(n:ℝ) = 2) : (scale β X)^n = X := by
  unfold scale
  rw [← Real.rpow_mul_natCast hX.le, show β/2*n = 1 by linarith, Real.rpow_one]

theorem volume_dilation (W : Set RealPair) (hT : 0 < T) :
    volume.real (T • W) = T^2 * volume.real W := by
  let : Measure.IsAddHaarMeasure (volume : Measure RealPair) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume hT.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [Module.finrank_prod, measureReal_def]

theorem region_bound (hT : 0 < T) (hb : T*R ≤ P) {x : RealPair}
    (hx : x ∈ T • region f n positive critical lo hi R s) :
    x ≠ 0 ∧ |x.1| ≤ P ∧ |x.2| ≤ P := by
  obtain ⟨p,hp,rfl⟩ := Set.mem_smul_set.mp hx
  have hr : rho (T • p) ≤ P := by
    rw [rho_scale hT.le]
    exact (mul_le_mul_of_nonneg_left hp.2.2.2.1 hT.le).trans hb
  exact ⟨smul_ne_zero hT.ne' hp.1,(coor _).1.trans hr,(coor _).2.trans hr⟩

theorem volume_bound (hT : 0 < T) (hR : 0 ≤ R) (hb : T*R ≤ P) :
    |volume.real (T • region f n positive critical lo hi R s)| ≤ 4 * P^2 := by
  have hP := (mul_nonneg hT.le hR).trans hb
  have h : -P ≤ P := by linarith
  have hs : T • region f n positive critical lo hi R s ⊆
      Set.Icc (-P) P ×ˢ Set.Icc (-P) P := by
    intro x hx
    obtain ⟨_,hx,hy⟩ := region_bound hT hb hx
    exact ⟨abs_le.mp hx,abs_le.mp hy⟩
  rw [abs_of_nonneg measureReal_nonneg,Measure.volume_eq_prod]
  refine (measureReal_mono hs ?_).trans ?_
  · rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_Icc_lt_top.ne) (measure_Icc_lt_top.ne)
  · rw [measureReal_prod_prod,Real.volume_real_Icc_of_le h]
    exact le_of_eq (by ring)

def window (P : ℝ) (W : Set RealPair) : Finset Vector :=
  let N : ℤ := ⌊P⌋₊
  ((Icc (-N) N) ×ˢ (Icc (-N) N)).filter fun v => embed v ∈ W

theorem window_iff (hT : 0 < T) (hb : T*R ≤ P) (v : Vector) :
    v ∈ window P (T • region f n positive critical lo hi R s) ↔
    embed v ∈ T • region f n positive critical lo hi R s := by
  simp only [window,mem_filter,mem_product,mem_Icc]
  refine ⟨And.right,fun hv => ⟨?_,hv⟩⟩
  have h (z : ℤ) (hz : |(z:ℝ)| ≤ P) : -(⌊P⌋₊:ℤ) ≤ z ∧ z ≤ ⌊P⌋₊ := by
    apply abs_le.mp
    rw [← Int.natCast_natAbs]
    exact_mod_cast Nat.le_floor (by simpa using hz : (z.natAbs:ℝ) ≤ P)
  obtain ⟨_,hx,hy⟩ := region_bound hT hb hv
  exact ⟨h _ hx,h _ hy⟩

theorem window_box (hT : 0 < T) (hb : T*R ≤ P) {v : Vector}
    (hv : v ∈ window P (T • region f n positive critical lo hi R s)) :
    v ≠ 0 ∧ (v.1.natAbs:ℝ) ≤ P ∧ (v.2.natAbs:ℝ) ≤ P := by
  obtain ⟨h,hx,hy⟩ := region_bound hT hb ((window_iff hT hb v).mp hv)
  refine ⟨fun e => h (by simp [e,embed]), ?_, ?_⟩
  · simpa [embed] using hx
  · simpa [embed] using hy

end BeyondBox.RankGrid
