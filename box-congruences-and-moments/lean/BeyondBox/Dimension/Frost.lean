module

public import BeyondBox.Dimension.Spacing

/-!
# Combining the mesh and separation bounds at every intermediate radius
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

open Grids
namespace Cantor

variable {b M P r : ℕ} {U V X Y Z Δ : ℝ}

open MeasureTheory
variable {E : Set ℝ} {s c σ ρ : ℝ}

namespace Family

variable (F : Family)

private theorem power_scale (ht : 0 < t) (hr : 0 < R) (hs : s < 1)
    (hu : t ≤ 1/R) : R^(1-s)*t ≤ t^s := by
  have hl : R ≤ 1/t := (le_div_iff₀ ht).mpr (by rw [mul_comm]; exact (le_div_iff₀ hr).mp hu)
  refine (mul_le_mul_of_nonneg_right (rpow_le_rpow hr.le hl (sub_nonneg.mpr hs.le)) ht.le).trans_eq ?_
  rw [one_div,inv_rpow ht.le,← rpow_neg ht.le,← rpow_add_one ht.ne',
    show -(1-s)+1=s by ring]

def Frost (s : ℝ) :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ (t x : ℝ) (E : Set ℝ), E ⊆ unit → 0 < t →
    (∀ y ∈ E, |F.value y-x| ≤ t) → volume.real E ≤ K*t^s

theorem small_scales (hs : 0 < s) (hl : s < exponent F.d) :
    ∃ n : ℕ, ∀ (t x : ℝ) (E : Set ℝ), E ⊆ unit → 0 < t → t ≤ 1/(F.level n).R →
      (∀ y ∈ E, |F.value y-x| ≤ t) →
      volume.real E ≤ (12800*(scale F.d)^2+3+512*scale F.d)*t^s := by
  have hs' := hl.trans (exponent_lt F.degree)
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((F.atom_bound hl).and (F.mesh_bound hs'))
  refine ⟨n,?_⟩
  intro t x E hE ht hu h
  obtain ⟨j,hj,ha,hb⟩ := F.localized ht hu
  let R := (F.level j).R
  let X := (F.step j).X
  let C := scale F.d
  let m := (F.level j).size
  have hr : 0 < R := (F.level j).rp
  have hx : 0 < X := (F.step j).positive
  have hc : 0 < C := scale_pos _
  have hm : 0 < m := (F.level j).hp
  have hz : 0 < t^s := by positivity
  change volume.real E ≤ (12800*C^2+3+512*C)*t^s
  rcases le_total t (1/X) with ht'|ht'
  · have h₁ : R^2*t ≤ t^s :=
      (mul_le_mul_of_nonneg_right (hn j hj).2 ht.le).trans (power_scale ht hx hs' ht')
    have h₂ : 1/((F.level (j+1)).size:ℝ) ≤ t^s := by
      refine (hn _ (show n ≤ j+1 by omega)).1.trans ?_
      rw [one_div,← inv_rpow (F.level _).rp.le]
      exact rpow_le_rpow (by have := (F.level (j+1)).rp; positivity) (by rwa [one_div] at ha) hs.le
    refine (F.separated_mass hE ht h j).trans ?_
    change 12800*C^2*R^2*t+3/((F.level (j+1)).size:ℝ) ≤ _
    rw [show 3/((F.level (j+1)).size:ℝ) = 3*(1/((F.level (j+1)).size:ℝ)) by ring]
    linarith [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ C^2),
      show 0 < C*t^s by positivity]
  have h₁ : R*(1/(m:ℝ)) ≤ R^(1-s) := by
    rw [rpow_sub hr,rpow_one,div_eq_mul_one_div R]
    exact mul_le_mul_of_nonneg_left (hn j hj).1 hr.le
  refine (F.mesh hE ht.le h j).trans ?_
  calc
    256*C*R*(t+1/X)/m = 256*C*(R*(1/m))*(t+1/X) := by ring
    _ ≤ 256*C*(R^(1-s))*(2*t) := by
      have hh : t+1/X ≤ 2*t := by linarith
      gcongr
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (power_scale ht hr hs' hb) hc.le,
                           show 0 ≤ C^2*t^s by positivity]

theorem frost (hs : 0 < s) (hl : s < exponent F.d) : F.Frost s := by
  obtain ⟨n,hn⟩ := F.small_scales hs hl
  let K := 12800*(scale F.d)^2+3+512*scale F.d
  let R := (F.level n).R
  have hr : 0 < R := (F.level n).rp
  have hs' := scale_pos F.d
  have hk : 1 ≤ K := by unfold K; nlinarith
  refine ⟨K+R^s,le_add_of_le_of_nonneg hk (by positivity),?_⟩
  intro t x E he ht h
  rcases le_total t (1/R) with h₁|h₁
  · exact (hn t x E he ht h₁ h).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  have h₂ : 1 ≤ R*t := (div_le_iff₀' hr).mp h₁
  have hh := Real.one_le_rpow h₂ hs.le
  rw [mul_rpow hr.le ht.le] at hh
  exact (measureReal_mono he finite_unit).trans
    (by rw [unit,Real.volume_real_Ico]; norm_num; nlinarith [show 0 < t^s by positivity])

end Family

end Cantor

end Correlation

end BeyondBox.Pairs
