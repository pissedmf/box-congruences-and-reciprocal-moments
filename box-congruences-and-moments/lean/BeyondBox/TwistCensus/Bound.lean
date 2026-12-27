module

public import BeyondBox.TwistCensus.Arc
public import BeyondBox.TwistCensus.Height

/-!
# Uniform per-root packing at both physical cutoffs
-/

@[expose] public section

noncomputable section

open Real Finset Filter BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open scoped Classical

namespace BeyondBox.TwistCensus

variable {A B : ℤ} {α C X : ℝ} {m : ℕ}

def cost (F : Fan A B) (L : ℝ) :=
  max 16 (max F.cost (max (hCost A B) (max (mCost A B) L)))

lemma cost_one (F : Fan A B) (L : ℝ) : 16 ≤ cost F L := le_max_left _ _

lemma cost_linear (F : Fan A B) (L : ℝ) : L ≤ cost F L :=
  (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))

/-- A uniform root class. The profile enters only via the fixed square
part and the determinant congruence. -/
theorem root_bound (F : Fan A B) (L : ℝ) (S : Finset Vec)
    (hd : 4*A^3+27*B^2 ≠ 0) (ha : α ≤ 1/8) (hX : 0 < X) (hm : 0 < m)
    (hv : ∀ v ∈ S, Admits A B α X v ∧ sq A B v = m)
    (hg : ∀ v ∈ S, ∀ w ∈ S, (m:ℤ)^2 ∣ cross v w) :
    ArcBound S H (cost F L) (sqrt X) m (sqrt (sqrt X * m)) := by
  let U := sqrt (sqrt X * m)
  have he : U^2 = sqrt X * m := Real.sq_sqrt (by positivity)
  have hp : 0 < U := by unfold U; positivity
  have h16 := cost_one F L
  have h1 : 1 ≤ cost F L := by linarith
  have hs : F.cost ≤ cost F L := (le_max_left _ _).trans (le_max_right _ _)
  have hh : hCost A B ≤ cost F L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hq : mCost A B ≤ cost F L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have gap (v : Vec) (h : v ∈ S) (w : Vec) (h' : w ∈ S) (hne : cross v w ≠ 0) :
      (m:ℝ)^2 ≤ |(cross v w : ℝ)| := by
    have hdiv : (m:ℤ)^2 ∣ |cross v w| := by
      obtain ⟨k,hk⟩ := hg v h w h'
      rw [hk, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact dvd_mul_right _ _
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr hne) hdiv
  refine ⟨h1, by positivity, by positivity, hp, he, ?_, ?_, ?_, ?_⟩
  · rintro ⟨v,h⟩
    obtain ⟨h,he'⟩ := hv v h
    rw [← he']
    exact (h.cuts hd ha).2.trans (mul_le_mul_of_nonneg_right
      (hq.trans (by nlinarith : cost F L ≤ cost F L ^ 2)) (by positivity))
  · exact fun v h => ((hv v h).1.cuts hd ha).1.trans (mul_le_mul_of_nonneg_right hh
      (by positivity))
  · let R := S.filter fun v => H v < U
    have h := ball (S := R) (show (0:ℝ) < m by positivity) hp
      (fun v h => ⟨(hv v (mem_filter.mp h).1).1.reg, (mem_filter.mp h).2.le⟩)
      (fun v h w h' => gap v (mem_filter.mp h).1 w (mem_filter.mp h').1)
    rw [he, pow_two, mul_div_mul_right _ _ (show (m:ℝ) ≠ 0 by positivity)] at h
    exact h.trans (mul_le_mul_of_nonneg_right h16 (by positivity))
  · intro Y hy
    refine (F.arcs (annulus S H Y) (U := U) (m := m) (hp.trans_le hy)
      (by positivity) ?_ ?_).trans (mul_le_mul_of_nonneg_right hs (by positivity))
    · intro v h
      obtain ⟨h,hy,hy'⟩ := mem_filter.mp h
      obtain ⟨h,he'⟩ := hv v h
      refine ⟨h.reg, hy, hy'.le, ?_⟩
      rw [h.factor, abs_of_nonneg (by positivity), he',
        show U^4 = (U^2)^2 by ring, he, mul_pow, Real.sq_sqrt hX.le]
      exact mul_le_mul_of_nonneg_right h.le (by positivity)
    · exact fun v h w h' => gap v (mem_filter.mp h).1 w (mem_filter.mp h').1

end BeyondBox.TwistCensus
