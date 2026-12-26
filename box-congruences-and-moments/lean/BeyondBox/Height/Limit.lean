module

public import BeyondBox.Polarization.Comparison
public import BoxMoments.Geometry.Diagonal

/-!
# Simultaneous height limits with bounded errors

Take one ultrafilter for all classes on all higher models. This avoids
countability assumptions about the real vector space of classes.
-/

@[expose] public section

noncomputable section

open Filter Topology Set BoxMoments
open scoped Classical

namespace BeyondBox.Height

variable {Ω : Type*} {l : Filter Ω} {v : Ω → ℝ} {f g : Ω → ℝ} {a b : ℝ}

def Dominated (l : Filter Ω) (f g : Ω → ℝ) := ∃ C : ℝ, ∀ᶠ z in l, f z ≤ g z + C

def Same (l : Filter Ω) (f g : Ω → ℝ) := Dominated l f g ∧ Dominated l g f

def Moderate (l : Filter Ω) (v f : Ω → ℝ) := ∃ C : ℝ, ∀ᶠ z in l, |f z| ≤ C * v z

def Limit (l : Filter Ω) (v f : Ω → ℝ) (a : ℝ) :=
  Tendsto (fun z => f z / v z) l (𝓝 a)

theorem simultaneous {ι : Type*} [l.NeBot] {h : ι → Ω → ℝ} (hv : Tendsto v l atTop)
    (hh : ∀ X, Moderate l v (h X)) :
    ∃ c : ι → ℝ, ∀ X, Limit (Ultrafilter.of l) v (h X) (c X) := by
  have one (X) : ∃ b, Limit (Ultrafilter.of l) v (h X) b := by
    obtain ⟨C,hC⟩ := hh X
    let r := fun z => h X z / v z
    have hr : ∀ᶠ z in l, r z ∈ Icc (-C) C := by
      filter_upwards [hC,hv.eventually (eventually_gt_atTop 0)] with z hz hp
      exact abs_le.mp (by rw [show r z = _ from rfl,abs_div,abs_of_pos hp];exact (div_le_iff₀ hp).mpr hz)
    have hs : ↑((Ultrafilter.of l).map r) ≤ 𝓟 (Icc (-C) C) :=
      le_principal_iff.mpr (hr.filter_mono (Ultrafilter.of_le l))
    obtain ⟨y,_,hy⟩ := isCompact_Icc.ultrafilter_le_nhds _ hs
    exact ⟨y,hy⟩
  exact Classical.axiomOfChoice one

theorem Limit.le [l.NeBot] (hf : Limit l v f a) (hg : Limit l v g b)
    (hv : Tendsto v l atTop) (h : Dominated l f g) : a ≤ b := by
  obtain ⟨C,hC⟩ := h
  have hb := Tendsto.add hg (hv.const_div_atTop C)
  rw [add_zero] at hb
  refine le_of_tendsto_of_tendsto hf hb ?_
  filter_upwards [hC,hv.eventually (eventually_gt_atTop 0)] with z hz hp
  rw [← add_div]
  exact div_le_div_of_nonneg_right hz hp.le

theorem Limit.eq [l.NeBot] (hf : Limit l v f a) (hg : Limit l v g b)
    (hv : Tendsto v l atTop) (h : Same l f g) : a = b :=
  le_antisymm (hf.le hg hv h.1) (hg.le hf hv h.2)

theorem Limit.add (hf : Limit l v f a) (hg : Limit l v g b) :
    Limit l v (fun z => f z + g z) (a+b) := by
  simpa [Limit,add_div] using Tendsto.add hf hg

theorem Limit.mul (hf : Limit l v f a) (r : ℝ) :
    Limit l v (fun z => r * f z) (r*a) := by
  simpa [Limit,mul_div_assoc] using Tendsto.const_mul r hf

theorem Limit.upper [l.NeBot] (hf : Limit l v f a) (hv : Tendsto v l atTop)
    (h : Dominated l f (fun z => b * v z)) : a ≤ b := by
  apply hf.le _ hv h
  apply tendsto_const_nhds.congr'
  filter_upwards [hv.eventually (eventually_gt_atTop 0)] with z hz
  exact (mul_div_cancel_right₀ b hz.ne').symm

theorem Limit.bounded [l.NeBot] (hf : Limit l v f a) (hv : Tendsto v l atTop)
    (h : ∃ C : ℝ, ∀ᶠ z in l, f z ≤ C) : a ≤ 0 := by
  obtain ⟨C,hC⟩ := h
  exact hf.upper hv ⟨C,by simpa using hC⟩

end BeyondBox.Height
