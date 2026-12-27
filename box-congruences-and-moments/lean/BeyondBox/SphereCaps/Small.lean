module

public import BeyondBox.SphereCaps.Transfer
public import BeyondBox.SphereCaps.Metric

/-!
# The critical radius and a polynomial equation for all sites
-/

@[expose] public section

noncomputable section

open Finset Real MvPolynomial BeyondBox.SphereBands
open scoped Classical

namespace BeyondBox.SphereCaps

variable {Q : Form} {t : ℕ} {c : Vec ℚ} {u : ℚ} {r R : ℝ} {z : Vec ℝ} {ξ : ℝ}
  {b : ℕ} {w : Vec ℤ} {S : Finset (Vec ℤ)}

theorem cleared_norm (hw : ∀ i, (b : ℚ) * c i = (w i : ℚ)) (hu : (u : ℝ) = R ^ 2)
    (hs : RationalSites Q c u z r S) {X : Fin t → Vec ℤ} (hx : ∀ i, X i ∈ S)
    (i : Fin t) : Q.q (fun k => (clear b w X (i,k) : ℝ)) = ((b : ℝ) * R)^2 := by
  have he : Q.q (fun k => (X i k : ℝ) - (c k : ℝ)) = R^2 := by
    have h₀ := congrArg ((↑) : ℚ → ℝ) (hs _ (hx i)).1
    rw [Q.q_rat_real] at h₀
    simpa [hu] using h₀
  have he' : (fun k => (clear b w X (i,k) : ℝ)) =
      (fun k => (b : ℝ) * ((X i k : ℝ) - (c k : ℝ))) := by
    funext k
    have hw' : (b : ℝ) * (c k : ℝ) = (w k : ℝ) := by exact_mod_cast hw k
    simp [clear,mul_sub,hw']
  rw [he',Q.q_scale,he,mul_pow]

/-- Keeping the content in the height of the differences gives the full
denominator saving. -/
theorem size_bound (j : Fin t) {X : Fin t → Vec ℤ}
    (hb : 0 < b) (hr : 1 ≤ r) (hξ : 0 < ξ) (hw : Nat.Coprime b (content w))
    (hx : ∀ i, InCube z r (X i)) (hd : diff j (clear b w X) ≠ 0) {B : ℝ}
    (hh : h (clear b w X) ≤ (2+ξ) * h (diff j (clear b w X)) + B) :
    (size (clear b w X) : ℝ) ≤ exp B * 2 ^ (2+ξ) * r ^ (2+ξ) := by
  have hv : clear b w X ≠ 0 := by intro hz; apply hd; funext i; simp [hz,diff]
  have hc : 1 ≤ (content (clear b w X) : ℝ) := Nat.one_le_cast.mpr (content_pos _ hv)
  have hlog := log_nonneg hc
  have h₁ := diff_height j b w X hb hr hw hx hd
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2+ξ by positivity)
  have hs : log (size (clear b w X) : ℝ) ≤ B + log (2*r) * (2+ξ) := by
    unfold h at hh h₂
    linarith only [hh,h₂,hlog,mul_nonneg hξ.le hlog]
  rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_def_of_pos (by positivity),← exp_add]
  exact (exp_log (Nat.cast_pos.mpr (size_pos _ hv))).symm.trans_le (exp_le_exp.mpr hs)

theorem DifferenceBound.small (h : DifferenceBound Q) : SmallCap Q := by
  intro ξ hξ
  obtain ⟨t,j,P,B,hP,h⟩ := h ξ hξ
  obtain ⟨M,hM,hq⟩ := Q.metric
  let C := max 1 (M * (exp B * 2 ^ (2+ξ)))
  refine ⟨C,P.totalDegree,le_max_left _ _,?_⟩
  intro b w c u R hb hw hc hR hu z r S hr ht hs
  have hu' : 0 < u := by exact_mod_cast (show (0 : ℝ) < u by rw [hu]; positivity)
  apply cut_from_tuples hP hb hc hu'
  intro X hx
  by_contra hn
  have he := cleared_norm hc hu hs hx
  have hp : 0 < (b : ℝ) * R := by positivity
  obtain ⟨hd,hh⟩ := h (clear b w X) ⟨_,sq_pos_of_pos hp,he⟩ hn
  have hz : ∀ i, InCube z r (X i) := fun i => (hs _ (hx i)).2
  have hsize := size_bound j hb hr hξ hw hz hd hh
  have hl := (hq _ _ hp (he j)).2 _ (fun k => entry_size (clear b w X) (j,k))
  apply (not_le.mpr ht)
  calc
    _ ≤ _ := hl
    _ ≤ M * (exp B * 2 ^ (2+ξ) * r ^ (2+ξ)) :=
      mul_le_mul_of_nonneg_left hsize (zero_le_one.trans hM)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end BeyondBox.SphereCaps
