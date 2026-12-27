module

public import BeyondBox.TwistRank.Pullback
public import BeyondBox.TwistRank.Wronskian
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The genus bound from odd map identities
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.TwistRank

theorem Cubic.degree_gap {f : Cubic} (hs : f.simpleRoots) (A B : ℚ[X])
    (hw : W A B ≠ 0) (hp : f.form A B * B ≠ 0) :
    2*(W A B).natDegree + 2 < (f.form A B * B).natDegree := by
  obtain ⟨hF,hB⟩ := mul_ne_zero_iff.mp hp
  rw [natDegree_mul hF hB]
  rcases lt_or_ge B.natDegree A.natDegree with h|h
  · have := W_bound _ _ hw
    rw [f.leading h]
    omega
  obtain ⟨u,hu⟩ := shift_lower h hB hw
  have hw' : W (A-C u*B) B ≠ 0 := by rwa [W_shift]
  have ha : A-C u*B ≠ 0 := by
    intro he
    rw [he] at hw'
    simp [W] at hw'
  have hdeg := Cubic.trailing hs u ha hB hu
  rw [sub_add_cancel] at hdeg
  have hle := W_bound _ _ hw'
  rw [W_shift] at hle
  omega

/-- The regular-differential degree bound uses the affine identity,
without invoking an identification of spaces of differentials. -/
theorem SectionMap.regular {f : Cubic} (h : f.simpleRoots) {F : ℚ[X]}
    (hs : Squarefree F) {g : ℕ} (hg : F.natDegree = 2*g + 2) (m : SectionMap f F) :
    m.L.natDegree < g := by
  obtain ⟨-,hp,hL⟩ := m.pullback hs
  have w : W m.A m.B ≠ 0 := m.jacobian_ne
  have hgap := Cubic.degree_gap h m.A m.B w hp
  have he : f.form m.A m.B * m.B * m.L^2 = F*(W m.A m.B)^2 := m.equation
  have hd := congrArg Polynomial.natDegree he
  rw [natDegree_mul hp (pow_ne_zero _ hL),natDegree_mul hs.ne_zero (pow_ne_zero _ w),
    natDegree_pow,natDegree_pow,hg] at hd
  omega

theorem rank_of_differentials {r g : ℕ} (L : Fin r → ℚ[X]) (hd : ∀ i, (L i).natDegree < g)
    (hi : ∀ a : Fin r → ℚ, ∑ i, C (a i) * L i = 0 → ∀ i, a i = 0) :
    r ≤ g := by
  let v (i : Fin r) (j : Fin g) : ℚ := (L i).coeff j
  have h : LinearIndependent ℚ v := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro a ha
    apply hi
    ext k
    rw [finsetSum_coeff,coeff_zero]
    simp only [coeff_C_mul]
    by_cases hk : k < g
    · have := congrFun ha ⟨k,hk⟩
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,v] using this
    exact Finset.sum_eq_zero fun i _ => by
      rw [coeff_eq_zero_of_natDegree_lt ((hd i).trans_le (le_of_not_gt hk)),mul_zero]
  simpa only [Fintype.card_fin,Module.finrank_pi] using h.fintype_card_le_finrank

/-- The rank constraint in the spectrum is redundant for separable cubics. -/
theorem genus_bound {r g : ℕ} {f : Cubic} (h : f.simpleRoots) {F : ℚ[X]}
    (hs : Squarefree F) (hg : F.natDegree = 2*g + 2)
    (m : Fin r → SectionMap f F)
    (hi : ∀ a : Fin r → ℚ, ∑ i, C (a i) * (m i).L = 0 → ∀ i, a i = 0) :
    r ≤ g :=
  rank_of_differentials (fun i => (m i).L) (fun i => (m i).regular h hs hg) hi

end BeyondBox.TwistRank
