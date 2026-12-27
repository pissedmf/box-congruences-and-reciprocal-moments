module

public import BeyondBox.SphereCaps.Scale
public import BeyondBox.SphereCaps.Conditions
public import BeyondBox.SphereCaps.Metric

/-!
# Uniform rational-centre estimate
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.SphereCaps

variable {Q : Form} {c : Vec ℚ} {R r ε : ℝ} {z : Vec ℝ} {S : Finset (Vec ℤ)}

theorem rational_sites (hs : S.Nonempty) (he : Sites Q (embed c) R z r S) :
    ∃ u : ℚ, (u : ℝ) = R ^ 2 ∧ RationalSites Q c u z r S := by
  obtain ⟨x,hx⟩ := hs
  let u := Q.q (fun i => (x i : ℚ) - c i)
  have hu : (u : ℝ) = R ^ 2 := (norm_cast Q x c).symm.trans (he _ hx).1
  refine ⟨u,hu,?_⟩
  intro y hy
  refine ⟨Rat.cast_injective (α := ℝ) ?_,(he _ hy).2⟩
  exact (norm_cast Q y c).symm.trans ((he _ hy).1.trans hu.symm)

theorem small_to_rational (h : SmallCap Q) (hcurve : CurveBound) :
    RationalEstimate Q := by
  intro ε hε
  have hθ : 0 < ε/2 := by positivity
  obtain ⟨C,D,hC,hsmall⟩ := h _ hθ
  obtain ⟨K,hK,hk⟩ := hcurve D _ hθ
  obtain ⟨M,hM,hm⟩ := Q.metric
  let Z := (4 * (1+M*(2*C)))^3
  let A := Z + K + 300*C*K
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,hA,?_⟩
  intro c R z r S hR hr hs
  let b := den (embed c)
  have hb0 := den_spec (den_rat c)
  obtain ⟨hb,w,hw⟩ := hb0
  have hb' : 1 ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have hc : Nat.Coprime b (content w) := lowest (c := embed c) hb hw
  have hw' (i) : (b : ℚ) * c i = (w i : ℚ) := by
    have hwi : (b : ℝ) * (c i : ℝ) = (w i : ℝ) := hw i
    exact_mod_cast hwi
  have he := estimate_one hε hr (Nat.cast_nonneg b) hR
  have hz : Z ≤ A * estimate b R r ε := by
    have ha : Z ≤ A := by unfold A; linarith [show 0 < 300*C*K by positivity]
    exact ha.trans (le_mul_of_one_le_right hA.le he)
  rcases S.eq_empty_or_nonempty with h₀ | h₀
  · rw [h₀,card_empty,Nat.cast_zero]
    exact hZ.trans hz
  obtain ⟨u,hu,ht⟩ := rational_sites h₀ hs
  have hupos : 0 < u := by exact_mod_cast (show (0 : ℝ) < u by rw [hu]; positivity)
  by_cases hL : (b : ℝ) * R ≤ 2*C
  · have hle : R ≤ 2*C := (le_mul_of_one_le_left hR.le hb').trans hL
    refine (bounded_cube (z := embed c) (r := M*(2*C)) (by positivity) ?_).trans hz
    intro x hx i
    exact ((hm _ _ hR (hs _ hx).1).1 i).trans (mul_le_mul_of_nonneg_left hle (by positivity))
  by_cases hr' : 1 ≤ r
  swap
  · have hle : r ≤ M*(2*C) := by nlinarith
    exact (bounded_cube (r := M*(2*C)) (z := z) (by positivity)
      (fun x hx i => ((hs _ hx).2 i).trans hle)).trans hz
  have localBound (s : ℝ) (hs₁ : 1 ≤ s) (hs₂ : C*s^(2+ε/2) < (b : ℝ) * R)
      (T : Finset (Vec ℤ)) (hT : T ⊆ S) (a : Vec ℝ) (ha : ∀ x ∈ T, InCube a s x) :
      (T.card : ℝ) ≤ K*(1+s)^(ε/2) := by
    obtain ⟨G,hd,hp,hv⟩ := hsmall b w c u R hb hc hw' hR hu a s T hs₁ hs₂
      (fun x hx => ⟨(ht _ (hT hx)).1,ha x hx⟩)
    exact hk Q c u s a G T hupos (by positivity) hd hp
      (fun x hx => ⟨(ht _ (hT hx)).1,ha x hx,hv x hx⟩)
  by_cases ht' : C * r^(2+ε/2) < (b : ℝ)*R
  · apply (localBound r hr' ht' S (by rfl) z (fun x hx => (hs x hx).2)).trans
    have hKA : K ≤ A := by unfold A; linarith [show 0 < 300*C*K by positivity]
    exact mul_le_mul hKA (subpower_le hε hr (Nat.cast_nonneg b) hR) (by positivity) hA.le
  obtain ⟨s,hs₁,hs₂,h₁⟩ := choose_scale hC hr' hθ (lt_of_not_ge hL) (le_of_not_gt ht')
  have h₂ : C * s^(2+ε/2) < (b : ℝ)*R := by linarith [show 0 < C*s^(2+ε/2) by positivity]
  have hd := Q.cover hR (by positivity) hs₂ (by positivity) hs (localBound s hs₁ h₂)
  refine (hd.trans (cover_cost hC hK hs₁ hs₂ hθ (show ε/2+ε/2 = ε by ring) h₁)).trans ?_
  rw [mul_assoc (300*C*K)]
  exact mul_le_mul_of_nonneg_right (show 300*C*K ≤ A by unfold A; linarith)
    (zero_le_one.trans he)

end BeyondBox.SphereCaps
