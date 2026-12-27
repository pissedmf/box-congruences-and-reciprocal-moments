module

public import BeyondBox.GranvilleCount.Rules
public import BeyondBox.GranvilleCount.RealForm
public import BeyondBox.GranvilleCount.Unary
public import BeyondBox.GranvilleCount.Arguments

/-!
# Single-translate estimates give uniform progressions in all three parts
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter
open scoped Classical

namespace BeyondBox.GranvilleCount

open BeyondBox.GranvilleTwists

/-- Barroero--Widmer, Theorem 1.3, for the unary sublevel family. -/
def LineBW (f : ℤ[X]) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ m : ℕ, 0 < m →
    LineLattice (lineRegion f T m) (lineVol (realPoly f) T m) C

/-- The same single-translate estimate for the homogeneous sublevel family. -/
def PlaneBW (f : ℤ[X]) (n : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ m : ℕ, 0 < m →
    PlaneLattice (planeRegion f n T m) (binaryVol (realForm f n) n T m) (heightCap T) C

variable {f : ℤ[X]} {n : ℕ}

theorem LineBW.progress (h : LineBW f) (a : Part) {B : ℝ → Finset (IArg f)}
    (hb : fullHeight B iHeight) :
    Progress 1 (congruenceCount a (iValue f) f.natDegree B 1)
      (lineVol (realPoly f)) (lineDensity a f) := by
  obtain ⟨C,hC,h⟩ := h
  refine unary_progress hC ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  intro m hm k hk
  have hm' := (mem_below.mp hm).1
  have he := (mul_pos hm' (mem_below.mp hk).1).ne'
  let _ := modulus_nonzero he
  rw [lineCount_eq hb a hT, lineDensity_eq he]
  exact (h T hT m hm').bound hC.le fun _ _ hxy ↦ rule_mod a (eval_congr f _ hxy)

theorem PlaneBW.progress (h : PlaneBW f n) (hd : f.natDegree ≤ n)
    (hn : Even n) (hn' : 0 < n) (a : Part)
    {B : ℝ → Finset (RArg f n)} (hb : fullHeight B rHeight) :
    Progress 2 (congruenceCount a (rValue f n) n B 2)
      (binaryVol (realForm f n) n) (planeDensity a f n) := by
  obtain ⟨C,hC,h⟩ := h
  refine binary_progress hC.le ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  intro m hm k hk
  have hm' := (mem_below.mp hm).1
  have he := (mul_pos hm' (mem_below.mp hk).1).ne'
  let _ := modulus_nonzero he
  rw [planeCount_eq hb hd hn a hT, planeDensity_eq he]
  obtain ⟨hV,hV'⟩ := binaryVol_bounds (realForm f n) n hT m
  exact (h T hT m hm').bound hC.le (heightCap_ge_one hT) hV hV'
    (fun _ hv ↦ planeRegion_bound hd hn' hT hv) fun _ _ hxy ↦
      rule_mod a (form_congr f n _ hxy)

theorem realPoly_degree (f : ℤ[X]) : (realPoly f).natDegree = f.natDegree :=
  natDegree_map_eq_of_injective (f := Int.castRingHom ℝ) (Int.cast_injective (α := ℝ)) f

theorem line_input (h : LineBW f)
    (L : Family (IArg f) f.natDegree 1) (hF : L.F = iValue f) (hH : L.H = iHeight)
    (hD : Density (lineDensity .all f)) (a : Part) :
    0 < leadingVolume (realPoly f) ∧
    Progress 1 (L.congruences a 1) (lineVol (realPoly f)) (lineDensity a f) ∧
    VolumeEstimate 1 (exponent 1 f.natDegree) (leadingVolume (realPoly f))
      (lineVol (realPoly f)) ∧ Density (lineDensity a f) := by
  have hd : 3 ≤ (realPoly f).natDegree := by
    rw [realPoly_degree]
    exact L.gap
  refine ⟨leadingVolume_pos (by omega), ?_, ?_, lineDensity_restrict a hD⟩
  · rw [Family.congruences, hF]
    exact h.progress a (hH ▸ L.boxAt_full)
  · simpa only [realPoly_degree] using lineVol_estimate hd

theorem plane_input (h : PlaneBW f n) (hd : f.natDegree ≤ n) (hd' : n ≤ f.natDegree+1)
    (hn : Even n) (hs : (realPoly f).Separable)
    (L : Family (RArg f n) n 2) (hF : L.F = rValue f n) (hH : L.H = rHeight)
    (hD : Density (planeDensity .all f n)) (a : Part) :
    0 < MeasureTheory.volume.real (body (realForm f n)) ∧
    Progress 2 (L.congruences a 2) (binaryVol (realForm f n) n) (planeDensity a f n) ∧
    VolumeEstimate 2 (exponent 2 n) (MeasureTheory.volume.real (body (realForm f n)))
      (binaryVol (realForm f n) n) ∧ Density (planeDensity a f n) := by
  have h4 := L.gap
  have hf : f ≠ 0 := by intro he; simp [he] at hd'; omega
  obtain ⟨hpos,hvol⟩ := (regular_form hf hd hd' hs).volume_estimate (by omega)
  refine ⟨hpos, ?_, hvol, planeDensity_restrict a hD⟩
  rw [Family.congruences, hF]
  exact h.progress hd hn (by omega) a (hH ▸ L.boxAt_full)

end BeyondBox.GranvilleCount
