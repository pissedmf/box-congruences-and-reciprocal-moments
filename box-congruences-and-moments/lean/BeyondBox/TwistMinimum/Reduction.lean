module

public import BeyondBox.TwistMinimum.Basis

/-!
# A reduced planar basis with controlled inverse
-/

@[expose] public section

noncomputable section

open BeyondBox.TwistFrames BeyondBox.TwistDirections BeyondBox.TwistPlanar
open scoped Classical

namespace BeyondBox.TwistMinimum

variable {v w : Vec} {d g r : ℕ}

private theorem nearest (x y : ℝ) (hx : x ≠ 0) : ∃ k : ℤ, |y - x * k| ≤ |x| / 2 := by
  let k := ⌊y/x + 1/2⌋
  have h₁ : (k:ℝ) ≤ y/x + 1/2 := Int.floor_le _
  have h₂ : y/x + 1/2 < (k:ℝ) + 1 := Int.lt_floor_add_one _
  have h : |y/x - k| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨k,?_⟩
  rw [show y - x*k = x*(y/x - k) by rw [mul_sub, mul_div_cancel₀ _ hx],
    abs_mul, div_eq_mul_one_div |x| 2]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

private theorem two_coords {x y z t : ℝ} (hy : |y| ≤ |x|) (hz : |z| ≤ |x| / 2) :
    max |x| |y| * max |z| |t| ≤ |x*t - z*y| + (max |x| |y|)^2 / 2 := by
  rw [max_eq_left hy, mul_max_of_nonneg _ _ (abs_nonneg _), max_le_iff]
  constructor
  · linarith [abs_nonneg (x*t-z*y), mul_le_mul_of_nonneg_left hz (abs_nonneg x)]
  rw [← abs_mul]
  have h := abs_add_le (x*t-z*y) (z*y)
  rw [sub_add_cancel, abs_mul z y] at h
  linarith [mul_le_mul hz hy (abs_nonneg y) (by positivity)]

private theorem reduced (h : v ≠ 0) (w : Vec) :
    ∃ k : ℤ, let w' := mix v w (-k,1)
             H v * H w' ≤ |(cross v w':ℝ)| + (H v)^2/2 := by
  have hp := H_pos h
  unfold H at hp
  rcases le_total |(v.2:ℝ)| |(v.1:ℝ)| with hy | hy
  · rw [max_eq_left hy] at hp
    obtain ⟨k,hk⟩ := nearest _ (w.1:ℝ) (abs_pos.mp hp)
    let w' := mix v w (-k,1)
    have hc : |(w'.1:ℝ)| ≤ |(v.1:ℝ)|/2 := by
      simpa [w',mix,sub_eq_add_neg,add_comm] using hk
    refine ⟨k,?_⟩
    change H v * H w' ≤ |(cross v w':ℝ)| + (H v)^2/2
    simp only [H,cross,Int.cast_sub,Int.cast_mul]
    exact two_coords hy hc
  rw [max_eq_right hy] at hp
  obtain ⟨k,hk⟩ := nearest _ (w.2:ℝ) (abs_pos.mp hp)
  let w' := mix v w (-k,1)
  have hc : |(w'.2:ℝ)| ≤ |(v.2:ℝ)|/2 := by
    simpa [w',mix,sub_eq_add_neg,add_comm] using hk
  refine ⟨k,?_⟩
  change H v * H w' ≤ |(cross v w':ℝ)| + (H v)^2/2
  simp only [H,cross,Int.cast_sub,Int.cast_mul]
  rw [max_comm |(v.1:ℝ)|, max_comm |(w'.1:ℝ)|, abs_sub_comm, mul_comm (w'.1:ℝ),
    mul_comm (v.1:ℝ)]
  exact two_coords hy hc

/-- One shortest vector and a reduced companion suffice for both coordinate estimates. -/
theorem short_basis (hd : 0 < d) (hg : 0 < g) (r : ℕ) :
    ∃ v w : Vec, lat d g r v ∧ lat d g r w ∧ cross v w = (d:ℤ)*g ∧ v ≠ 0 ∧
      H v ≤ H w ∧ H v * H w ≤ 2 * ((d:ℝ)*g) := by
  obtain ⟨v,hv,hne,hmin⟩ := exists_shortest hd hg r
  obtain ⟨w,hw,hdet⟩ := companion hv hne hmin
  obtain ⟨k,hk⟩ := reduced hne w
  let z := mix v w (-k,1)
  change H v * H z ≤ |(cross v z:ℝ)| + (H v)^2/2 at hk
  have hz : lat d g r z := mix_lat hv hw _
  have he : cross v z = (d:ℤ)*g := by
    rw [← hdet]
    simp only [cross,z,mix]
    ring
  have hn : z ≠ 0 := by
    intro h
    have hpos : 0 < cross v z := by rw [he]; positivity
    simp [h,cross] at hpos
  have hm := hmin z hz hn
  refine ⟨v,z,hv,hz,he,hne,hm,?_⟩
  rw [he, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (by positivity)] at hk
  nlinarith [mul_le_mul_of_nonneg_left hm (H_pos hne).le]

end BeyondBox.TwistMinimum
