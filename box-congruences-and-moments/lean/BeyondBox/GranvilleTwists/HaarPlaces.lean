module

public import BeyondBox.GranvilleTwists.PadicEvents
public import BeyondBox.GranvilleCount.Places

/-!
# Identifying both families of local factors with their Haar probabilities
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.GranvilleTwists

namespace PadicReduction

variable (f : ℤ[X]) (n p : ℕ) [Fact p.Prime] (h : ℕ)

/-- Haar probability of the integral divisibility condition, including
the vacuous event of order zero. -/
theorem lineA_haar : lineA f p h = normalizedHaar (lineEvent p f h) := by
  let e := max 1 (2*h)
  let _ : NeZero (place p h) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
  let T := classSet (lineSystem.c (place p h))
    (event (fun t ↦ f.eval t) (fun _ ↦ 1) p h)
  have he : lineEvent p f h = red p e ⁻¹' (T : Set (ZMod (place p h))) := by
    ext x
    obtain ⟨a,ha⟩ := lineSystem.onto (place p h) (red p e x)
    change x ∈ lineEvent p f h ↔ red p e x ∈ T
    rw [← ha]
    exact (line_test f h (x := x) (a := a) ha.symm).trans
      (classSet_mem ((line_compatible f).periodic p h) a).symm
  rw [lineA,probability,lineSystem.prob_eq,he,fraction]
  exact (line_cylinder p e T).symm

/-- The Haar probability in two dimensions includes the primitive
condition even at exponent zero. -/
theorem planeA_haar : planeA f n p h = normalizedHaar (planeEvent p f n h) := by
  let e := max 1 (2*h)
  let _ : NeZero (place p h) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
  let T := classSet (planeSystem.c (place p h)) (event (formZ f n) content p h)
  have he : planeEvent p f n h = pair p e ⁻¹' (T : Set (Residue (place p h))) := by
    ext x
    obtain ⟨z,hz⟩ := planeSystem.onto (place p h) (pair p e x)
    change x ∈ planeEvent p f n h ↔ pair p e x ∈ T
    rw [← hz]
    exact (plane_test f n h (x := x) (z := z) hz.symm).trans
      (classSet_mem ((plane_compatible f n).periodic p h) z).symm
  rw [planeA,probability,planeSystem.prob_eq,he,fraction]
  exact (pair_cylinder p e T).symm

theorem primitive_probability :
    normalizedHaar (planeEvent p f n 0) = 1 - 1/(p:ℝ)^2 := by
  rw [← planeA_haar,plane_base f n p Fact.out]

end PadicReduction

end BeyondBox.GranvilleTwists
