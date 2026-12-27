module

public import BeyondBox.TwistCensus.Coordinates

/-!
# Determinant spacing in a fixed root class
-/

@[expose] public section

noncomputable section

open Real Finset Filter BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open scoped Classical

namespace BeyondBox.TwistCensus

def axis (v : Vec) : Bool := decide (|(v.2 : ℝ)| ≤ |(v.1 : ℝ)|)

def lead (v : Vec) : ℝ := if axis v then v.1 else v.2

def ratio (v : Vec) : ℝ :=
  if axis v then (v.2 : ℝ) / v.1 else (v.1 : ℝ) / v.2

variable {v w : Vec}

lemma lead_abs (v : Vec) : |lead v| = H v := by
  unfold lead axis H
  by_cases h : |(v.2 : ℝ)| ≤ |(v.1 : ℝ)|
  · simp [h]
  · simp [h, max_eq_right (le_of_not_ge h)]

lemma lead_ne (h : regular v) : lead v ≠ 0 :=
  abs_pos.mp ((lead_abs v).symm ▸ H_pos h)

lemma ratio_abs (hv : regular v) : |ratio v| ≤ 1 := by
  have hp := H_pos hv
  unfold ratio
  split
  next h =>
    have he : |(v.1 : ℝ)| = H v := by simpa [lead, h] using lead_abs v
    rw [abs_div, he, div_le_iff₀ hp, one_mul]
    exact le_max_right _ _
  next h =>
    have he : |(v.2 : ℝ)| = H v := by simpa [lead, h] using lead_abs v
    rw [abs_div, he, div_le_iff₀ hp, one_mul]
    exact le_max_left _ _

lemma det_ratio (hv : regular v) (hw : regular w) (he : axis v = axis w) :
    |(cross v w : ℝ)| = |ratio v - ratio w| * (H v * H w) := by
  have h1 := lead_ne hv
  have h2 := lead_ne hw
  rw [← lead_abs, ← lead_abs w, ← abs_mul, ← abs_mul]
  simp only [lead, ratio] at h1 h2 ⊢
  rw [he] at h1 ⊢
  cases h : axis w
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    congr 1
    unfold cross
    push_cast
    field_simp
  · simp only [h, ↓reduceIte] at h1 h2 ⊢
    rw [← abs_neg (cross v w : ℝ)]
    congr 1
    unfold cross
    push_cast
    field_simp
    ring

variable {S : Finset Vec} {m Y δ : ℝ}

def chart (v : Vec) := (side v, axis v)

/-- Each direction has only one representative after the sign has been
fixed. The line condition supplies the determinant lower bound. -/
theorem chart_count (hm : 0 < m) (hy : 0 < Y) (hd : 0 ≤ δ)
    (hv : ∀ v ∈ S, regular v ∧ H v ≤ Y)
    (hg : ∀ v ∈ S, ∀ w ∈ S, cross v w ≠ 0 → m^2 ≤ |(cross v w : ℝ)|)
    (hu : ∀ v ∈ S, ∀ w ∈ S, axis v = axis w → |ratio v - ratio w| ≤ δ) :
    (S.card : ℝ) ≤ 4 * (1 + 2*δ*Y^2/m^2) := by
  let F (i : Bool × Bool) := S.filter fun v => chart v = i
  have hb (i : Bool × Bool) : ((F i).card : ℝ) ≤ 1 + 2*δ*Y^2/m^2 := by
    have he {v w : Vec} (h : v ∈ F i) (h' : w ∈ F i) :
        side v = side w ∧ axis v = axis w :=
      Prod.mk.inj ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
    by_cases hn : (F i).Nonempty
    · obtain ⟨u, h⟩ := hn
      have hi : ratio u - δ ≤ ratio u + δ := by linarith
      refine (separated_in_interval (F i) ratio hi (show 0 < m^2/Y^2 by positivity)
        ?_ ?_).trans_eq ?_
      · intro v h'
        have hx := abs_le.mp (hu v (mem_filter.mp h').1 u (mem_filter.mp h).1 (he h' h).2)
        exact ⟨by linarith, by linarith⟩
      · intro v h1 w h2 hne
        have hs := (mem_filter.mp h1).1
        have ht := (mem_filter.mp h2).1
        obtain ⟨hvr, hvy⟩ := hv v hs
        obtain ⟨hwr, hwy⟩ := hv w ht
        have hx := hg v hs w ht (cross_ne hvr hwr (he h1 h2).1 hne)
        rw [det_ratio hvr hwr (he h1 h2).2] at hx
        rw [div_le_iff₀ (by positivity), sq Y]
        exact hx.trans (mul_le_mul_of_nonneg_left (mul_le_mul hvy hwy
          (H_pos hwr).le hy.le) (abs_nonneg _))
      · field_simp
        ring
    · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
      positivity
  have hsum : S.card = ∑ i : Bool × Bool, (F i).card :=
    card_eq_sum_card_fiberwise (fun v _ => mem_univ (chart v))
  rw [hsum, Nat.cast_sum]
  refine (sum_le_sum (fun i _ => hb i)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  norm_num

/-- The full disk estimate before any restriction on the real form. -/
theorem ball (hm : 0 < m) (hy : 0 < Y)
    (hv : ∀ v ∈ S, regular v ∧ H v ≤ Y)
    (hg : ∀ v ∈ S, ∀ w ∈ S, cross v w ≠ 0 → m^2 ≤ |(cross v w : ℝ)|) :
    (S.card : ℝ) ≤ 16 * (1 + Y^2/m^2) := by
  refine (chart_count hm hy (show (0:ℝ) ≤ 2 by norm_num) hv hg ?_).trans ?_
  · intro v h w h' _
    exact (abs_sub _ _).trans (by linarith [ratio_abs (hv v h).1, ratio_abs (hv w h').1])
  · field_simp
    nlinarith [sq_nonneg m]

end BeyondBox.TwistCensus
