module

public import BeyondBox.GranvilleCount.Laws
public import BeyondBox.GranvilleCount.Lattice
public import BeyondBox.GranvilleTwists.Coefficient

/-!
# The analytic hypotheses for distinct twists and discriminant counts
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter MeasureTheory
open scoped Classical

namespace BeyondBox.GranvilleCount

open BeyondBox.GranvilleTwists

variable {X : Type*} {f : ℤ[X]} {n j : ℕ} {V e : ℝ} {L : Family X n j}

/-- Local differences, including the factors at primes of content. -/
theorem series_product (J : FullInput L e V) :
    series (exponent j n) J.rho = ∑' m : ℕ, (m:ℝ)^(exponent j n) *
      (∏' p : Nat.Primes, (J.localProb p (m.factorization p) -
        J.localProb p (m.factorization p + 1))) := by
  rw [series]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m = 0
  · have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt L.gap
    have hj : 0 < (j:ℝ) := by exact_mod_cast L.pos
    have he : 0 < exponent j n := by unfold exponent; positivity
    simp [hm,Real.zero_rpow he.ne']
  · exact congrArg ((m:ℝ)^(exponent j n) * ·)
      (J.probability.sigma_product J.mass_pos J.product (Nat.pos_of_ne_zero hm)).tprod_eq.symm

theorem real_separable (h : (complexPoly f).Separable) : (realPoly f).Separable := by
  apply (Polynomial.separable_map (algebraMap ℝ ℂ)).mp
  rw [realPoly, Polynomial.map_map,
    show (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ by
      exact Subsingleton.elim _ _]
  exact h

def lineFull (L : Family (IArg f) f.natDegree 1)
    (hF : L.F = iValue f) (hH : L.H = iHeight)
    (hs : (f.map (Int.castRingHom ℂ)).Separable) (hb : LineBW f) :
    FullInput L 1 (leadingVolume (realPoly f)) where
  localProb := lineA f
  mass := 1
  real_pos := (line_input hb L hF hH (line_density (complex_simple hs)) .all).1
  mass_pos := one_pos
  probability := line_law (complex_simple hs)
  product := hasProd_one.congr_fun (fun p ↦ line_base f p p.property)
  estimates := by
    rw [← (line_local f).eq (line_law (complex_simple hs)) (line_base f)]
    exact ⟨_,(line_input hb L hF hH (line_density (complex_simple hs)) .all).2⟩

def planeSplit (L : Family (RArg f n) n 2) (hF : L.F = rValue f n) (hH : L.H = rHeight)
    (hd : f.natDegree ≤ n) (hd' : n ≤ f.natDegree+1) (hn : Even n)
    (hs : (f.map (Int.castRingHom ℂ)).Separable) (hb : PlaneBW f n) :
    SplitInput L 2 (volume.real (body (realForm f n))) := by
  have hA := plane_law hd hd' (complex_simple hs)
  have hD := plane_density hd hd' (complex_simple hs)
  have h := plane_input hb hd hd' hn (real_separable hs) L hF hH hD
  have hi (a : Part) :
      CountingInput L a 2 (volume.real (body (realForm f n))) (planeDensity a f n) :=
    ⟨_,(h a).2⟩
  refine ⟨⟨planeA f n, primitiveMass 1, (h .all).1, primitiveMass_pos 1, hA,
    all_primes_product.congr_fun (fun p ↦ plane_base f n p p.property),?_⟩,
    planeDensity .one f n,planeDensity .other f n,hi .one,hi .other⟩
  rw [← (plane_local f n).eq hA (plane_base f n)]
  exact hi .all

end BeyondBox.GranvilleCount
