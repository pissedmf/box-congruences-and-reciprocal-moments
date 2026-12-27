module

public import BeyondBox.GranvilleCount.Strips

/-!
# Finite positive real area for homogeneous forms and the cusp tail
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Classical

namespace BeyondBox.GranvilleCount

open scoped ENNReal Pointwise

def squareBox (B : ℝ) : Set (ℝ × ℝ) := Icc (-B) B ×ˢ Icc (-B) B

theorem mem_squareBox {B : ℝ} {z : ℝ × ℝ} :
    z ∈ squareBox B ↔ |z.1| ≤ B ∧ |z.2| ≤ B := by
  simp only [squareBox, mem_prod, mem_Icc, abs_le]

theorem squareBox_measure {B : ℝ} (hb : 0 ≤ B) :
    volume (squareBox B) = ENNReal.ofReal (4*B^2) := by
  rw [squareBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith : 0 ≤ B - -B)]
  congr 1
  ring

def body (F : ℝ × ℝ → ℝ) := {z | 0 < |F z| ∧ |F z| ≤ 1}

def area (F : ℝ × ℝ → ℝ) (B : ℝ) := volume.real (body F ∩ squareBox B)

/-- On both charts the real zeros are simple, including the possible zero at infinity. -/
structure RegularForm (F : ℝ × ℝ → ℝ) (n : ℕ) : Prop where
  continuous : Continuous F
  homogeneous : ∀ t : ℝ, ∀ z, F (t • z) = t^n * F z
  xchart : RegularChart (fun t ↦ F (1,t))
  ychart : RegularChart (fun t ↦ F (t,1))

variable {F : ℝ × ℝ → ℝ} {n : ℕ}

theorem RegularForm.tail (h : RegularForm F (n+2)) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 < B →
      volume (body F \ squareBox B) ≤ ENNReal.ofReal (C/B^n) := by
  obtain ⟨s,c,hc,hx⟩ := h.xchart.tail_cover n
  obtain ⟨t,d,hd,hy⟩ := h.ychart.tail_cover n
  refine ⟨1 + ((s.card:ℝ)*16*c + t.card*16*d), by positivity, fun B hb ↦ ?_⟩
  have hu : body F \ squareBox B ⊆
      cover s c B n ∪ Prod.swap ⁻¹' cover t d B n := by
    rintro ⟨x,y⟩ ⟨hm,hb'⟩
    have hf : |F (x,y)| ≤ 1 := hm.2
    have he : ¬ (|x| ≤ B ∧ |y| ≤ B) := fun hh ↦ hb' (mem_squareBox.mpr hh)
    rcases le_total |y| |x| with h₁ | h₁
    · have h₂ : B ≤ |x| := le_of_not_ge fun ho ↦ he ⟨ho, h₁.trans ho⟩
      have h₃ := abs_pos.mp (hb.trans_le h₂)
      left
      apply hx B hb x y h₂ h₁
      rw [← h.homogeneous x (1,y/x)]
      simpa only [Prod.smul_mk, smul_eq_mul, mul_one, mul_div_cancel₀ _ h₃] using hf
    · have h₂ : B ≤ |y| := le_of_not_ge fun ho ↦ he ⟨h₁.trans ho, ho⟩
      have h₃ := abs_pos.mp (hb.trans_le h₂)
      right
      apply hy B hb y x h₂ h₁
      rw [← h.homogeneous y (x/y,1)]
      simpa only [Prod.smul_mk, smul_eq_mul, mul_one, mul_div_cancel₀ _ h₃] using hf
  refine (measure_mono hu).trans ((measure_union_le _ _).trans ?_)
  have hes : volume (Prod.swap ⁻¹' cover t d B n) = volume (cover t d B n) := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap.measure_preimage (measurable_cover _ _ _ _).nullMeasurableSet
  rw [hes]
  refine (add_le_add (cover_volume s hc hb hn) (cover_volume t hd hb hn)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (by positivity))

theorem RegularForm.finite (h : RegularForm F (n+2)) (hn : 0 < n) :
    volume (body F) ≠ ∞ := by
  obtain ⟨C,_,hC⟩ := h.tail hn
  have hm := hC 1 zero_lt_one
  have hsub : body F ⊆ (body F \ squareBox 1) ∪ squareBox 1 :=
    fun z hz ↦ or_iff_not_imp_right.mpr fun h' ↦ ⟨hz,h'⟩
  refine ne_top_of_le_ne_top ?_
    ((measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add hm (squareBox_measure zero_le_one).le)))
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩

theorem RegularForm.positive (h : RegularForm F (n+2)) (hn : 0 < n) :
    0 < volume.real (body F) := by
  have he : ∃ t : ℝ, F (1,t) ≠ 0 := by
    by_contra! h0
    obtain ⟨d,hd,h'⟩ := h.xchart.2 0 (h0 0)
    have hz : HasDerivAt (fun t ↦ F (1,t)) 0 0 := by
      rw [show (fun t ↦ F (1,t)) = (fun _ : ℝ ↦ 0) from funext h0]
      exact hasDerivAt_const _ _
    exact hd (h'.unique hz)
  obtain ⟨x,hx⟩ := he
  have ha := abs_pos.mpr hx
  let r := (1 + |F (1,x)|)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right ha.le)
  have he' : |F (r • (1,x))| < 1 := by
    rw [h.homogeneous, abs_mul, abs_of_pos (pow_pos hr _)]
    refine (mul_le_mul_of_nonneg_right (pow_le_of_le_one hr.le hr' (by omega)) ha.le).trans_lt ?_
    rw [show r = (1 + |F (1,x)|)⁻¹ from rfl, inv_mul_lt_iff₀ (by positivity)]
    linarith
  let U := {z | 0 < |F z| ∧ |F z| < 1}
  have ho : IsOpen U := (isOpen_lt continuous_const h.continuous.abs).inter
    (isOpen_lt h.continuous.abs continuous_const)
  have hu : U.Nonempty := ⟨r • (1,x), by
    rw [h.homogeneous, abs_mul, abs_of_pos (pow_pos hr _)]
    exact mul_pos (pow_pos hr _) ha, he'⟩
  have hsub : U ⊆ body F := fun z hz ↦ ⟨hz.1, hz.2.le⟩
  exact ENNReal.toReal_pos ((ho.measure_pos volume hu).trans_le (measure_mono hsub)).ne'
    (h.finite hn)

theorem RegularForm.area_tail (h : RegularForm F (n+2)) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 < B →
      |area F B| ≤ C ∧ |area F B - volume.real (body F)| ≤ C/B^n := by
  obtain ⟨C,hc,hC⟩ := h.tail hn
  refine ⟨max C (volume.real (body F)), hc.trans_le (le_max_left _ _), fun B hb ↦ ?_⟩
  have hsub := measureReal_mono (inter_subset_left (s := body F) (t := squareBox B))
    (h.finite hn)
  have he := measureReal_inter_add_sdiff (μ := volume) (s := body F)
    (show MeasurableSet (squareBox B) from measurableSet_Icc.prod measurableSet_Icc) (h.finite hn)
  unfold area
  rw [abs_of_nonneg measureReal_nonneg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsub),
    ← eq_sub_of_add_eq' he]
  refine ⟨hsub.trans (le_max_right _ _), ?_⟩
  have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC B hb)
  rw [ENNReal.toReal_ofReal (by positivity)] at hm
  exact hm.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

end BeyondBox.GranvilleCount
