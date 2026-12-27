module

public import BeyondBox.ExpansionReduction.Classification
public import BeyondBox.ExpansionReduction.Binary
public import Mathlib.Data.Fintype.Pi

/-!
# Polynomial expansion on independent small-doubling inputs
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

open Function

variable {m p d k n : ℕ} [Fact p.Prime]
variable {S : Fin m → Finset (ZMod p)} {F : MvPolynomial (Fin m) (ZMod p)}
variable {ε M : ℝ}

/-- Full Cartesian product, with distinct independent sets in the different coordinates. -/
def values (S : Fin m → Finset (ZMod p)) (F : MvPolynomial (Fin m) (ZMod p)) :=
  (Fintype.piFinset S).image fun v => MvPolynomial.eval v F

lemma plane_subset {i j : Fin m} (hi : i ≠ j) {v : Fin m → ZMod p} (hv : InGrid S v) :
    binaryImage (plane F v i j) (S i) (S j) ⊆ values S F := by
  intro t ht
  obtain ⟨w, hw, rfl⟩ := mem_image.mp ht
  obtain ⟨hx,hy⟩ := mem_product.mp hw
  exact mem_image.mpr ⟨update (update v j w.2) i w.1,
    Fintype.mem_piFinset.mpr ((hv.change j hy).change i hx), (plane_value hi F v _ _).symm⟩

/-- All nonexceptional multivariate maps have an eligible binary restriction. -/
lemma large_grid_expansion (hF : F.totalDegree ≤ d)
    (hne : ¬ OneForm (MvPolynomial.map (up p) F)) (hp : d < p)
    (hs : ∀ i, (S i).card = n) (hs' : ∀ i, Small (S i) k) (hn : d < n)
    (hM : 0 < M) (hε : 0 < ε) (pc : Rectangles d k ε M) :
    min ((n:ℝ)^2) p / (2*(cost d k M*(n:ℝ)^ε)) ≤ ((values S F).card:ℝ) := by
  have hna : ¬ AllAligned S F := by
    intro ha
    exact hne ((all_aligned_oneForm ha hF (fun i => hn.trans_eq (hs i).symm)
      (fun _ he hd => cast_nonzero he (hd.trans_lt hp))).map (up p))
  unfold AllAligned Aligned at hna
  obtain ⟨v,hnv⟩ := not_forall.mp hna
  obtain ⟨hv,hnv⟩ := not_imp.mp hnv
  obtain ⟨i,hni⟩ := not_forall.mp hnv
  obtain ⟨j,hnj⟩ := not_forall.mp hni
  obtain ⟨hi,hnj⟩ := not_imp.mp hnj
  obtain ⟨he,hnj⟩ := not_imp.mp hnj
  obtain ⟨_,hnj⟩ := not_imp.mp hnj
  exact (row_expansion (plane_box hF hi v) he hp hnj (hs i) (hs j) (hs' i) (hs' j)
    hM hε pc).trans (Nat.cast_le.mpr (card_le_card (plane_subset hi hv)))

omit [Fact p.Prime] in
private lemma uniform_bound {C I : ℝ} (hC : 0 < C) (hI : 1 ≤ I) (hn : 0 < n)
    (hε : 0 < ε) (h : d < n → min ((n:ℝ)^2) p / (2*(C*(n:ℝ)^ε)) ≤ I) :
    (2*C+(d:ℝ)^2)⁻¹ * (n:ℝ)^(-ε) * min ((n:ℝ)^2) p ≤ I := by
  have hn' : 1 ≤ (n:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast hn) hε.le
  have hn0 : 0 < (n:ℝ)^ε := zero_lt_one.trans_le hn'
  have hD : 0 < 2*C+(d:ℝ)^2 := by positivity
  rw [Real.rpow_neg (by positivity), ← mul_inv, mul_comm, ← div_eq_mul_inv]
  rcases lt_or_ge d n with hl|hl
  · refine (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_).trans (h hl)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hn0.le
  · refine le_trans ?_ hI
    rw [div_le_one (by positivity)]
    exact (min_le_left _ _).trans
      ((pow_le_pow_left₀ (by positivity) (show (n:ℝ) ≤ d by exact_mod_cast hl) 2).trans
        ((le_add_of_nonneg_left (by positivity)).trans (le_mul_of_one_le_right hD.le hn')))

/-- Synthesis line 519, conditional only on the proposed plane estimate of line 509.
The constant is even independent of the number of coordinates. -/
theorem expansion_of_plane (pc : PlaneInput) (d k : ℕ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p m n : ℕ) [Fact p.Prime], 2 ≤ m →
      ∀ (F : MvPolynomial (Fin m) (ZMod p)) (S : Fin m → Finset (ZMod p)),
      F.totalDegree ≤ d → ¬ OneForm (MvPolynomial.map (up p) F) →
      (∀ i, (S i).card = n) → (∀ i, Small (S i) k) →
      c * (n:ℝ)^(-ε) * min ((n:ℝ)^2) p ≤ ((values S F).card : ℝ) := by
  obtain ⟨M,hM,hrect⟩ := rectangles_of_plane pc d k hε
  have hC := cost_positive d k hM
  refine ⟨(2*cost d k M+(d:ℝ)^2)⁻¹, by positivity, ?_⟩
  intro p m n hp hm F S hF hne hs hs'
  let i : Fin m := ⟨0,by omega⟩
  have hn := (card_pos.mpr (hs' i).1).trans_eq (hs i)
  have hnp : n ≤ p := by
    simpa only [ZMod.card, hs i] using card_le_univ (S i)
  have hv : (values S F).Nonempty := by
    let v := fun j => Classical.choose (hs' j).1
    have hv : InGrid S v := fun j => Classical.choose_spec (hs' j).1
    exact ⟨MvPolynomial.eval v F, mem_image_of_mem _ (Fintype.mem_piFinset.mpr hv)⟩
  exact uniform_bound hC (by exact_mod_cast card_pos.mpr hv) hn hε
    (fun hd => large_grid_expansion hF hne (hd.trans_le hnp) hs hs' hd hM hε hrect)

end BeyondBox.ExpansionReduction
