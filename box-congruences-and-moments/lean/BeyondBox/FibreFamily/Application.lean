module

public import BeyondBox.FibreFamily.LaurentTests
public import BeyondBox.FibreFamily.Model
public import BeyondBox.CurveValuation.Uniform

/-!
# The local low image bound with original Laurent contacts and bounded tests
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Scaling BeyondBox.Size BeyondBox.CurveValuation
open scoped Classical

namespace BeyondBox.FibreFamily

namespace Laurent

open CurveValuation.Geometric

variable {d : ℕ} {γ : Fin 2 → ℝ} {ζ δ : ℝ}

def precision (d E : ℕ) :=
  (univ : Finset (Fin 2 → Fin (E+1))).sup fun e =>
    (flags d (fun j => (e j).val)).sup fun p => allowance (flag p) d

theorem test_precision {E : ℕ} (κ : Fin 2 → ℕ) (hκ : ∀ i, κ i ≤ E)
    {p : Parameters d × Parameters d} (hp : p ∈ flags d κ) :
    allowance (flag p) d ≤ precision d E := by
  let e (i) : Fin (E+1) := ⟨κ i,Nat.lt_succ_of_le (hκ i)⟩
  have h := le_sup (f := fun a : Fin 2 → Fin (E+1) =>
    (flags d (fun j => (a j).val)).sup fun q => allowance (flag q) d) (mem_univ e)
  exact (le_sup (f := fun q => allowance (flag q) d) hp).trans h

/-- The coefficient conditions use the undilated Laurent point and
equation. The two further geometric inputs are ordinary filtered Hilbert
polynomials for the horizontal component, and density in its completed
branch. The output bounds the transcendence degree of the reduced low
coordinates at the generic point of that special component. -/
theorem local_bound (hr : ResultantInput) (hd : 0 < d) (hζ : 0 < ζ)
    (hγ : γ 0 + γ 1 < 1) (hδ : 0 < δ) :
    ∃ E L : ℕ, ∀ {K k : Type} [Field K] [Field k] {D : Scale K} {A : Subfield K}
      {z r : K} {m b p : ℕ} [CharP K p] {R : Root D A r m}
      (T : Data R γ d b k) (hg : T.gradient) (hc : T.contact),
      E ≤ m → L*b < m → E < p → p.Prime → ζ*m ≤ T.l →
      (∀ κ : Fin 2 → ℕ, 0 < κ 0+κ 1 → (∀ j, κ j ≤ E) →
        ∃ q ∈ flags d κ, T.passes (flag q)) →
      GaussField D A z → (T.formal hg hc).profile → (T.formal hg hc).dense →
      ((T.formal hg hc).imageDimension:ℝ) ≤ δ*m := by
  obtain ⟨E,hE⟩ := CurveValuation.local_bound hr hd hζ hγ hδ
  refine ⟨E,max E (precision d E),?_⟩
  intro K k _ _ D A z r m b p _ R T hg hc hm hb hp hprime hl ht G H hdense
  let S : Site d γ := {
    K := K
    D := D
    A := A
    z := z
    gauss := G
    m := m
    b := b
    r := r
    scaling := R
    table := (T.formal hg hc).raw
    constant := (T.formal hg hc).over
    prime := p
    isPrime := hprime }
  have fits : S.Fits ζ E := by
    refine ⟨hm,(Nat.mul_le_mul_right b (le_max_left _ _)).trans_lt hb,hp,hl,?_⟩
    intro κ hpos hκ
    obtain ⟨q,hq,hv⟩ := ht κ hpos hκ
    have he := (test_precision κ hκ hq).trans (le_max_right E _)
    have hi := (Nat.mul_le_mul_right b he).trans_lt hb
    exact ⟨q,hq,(T.raw_passes hg hc _ (hi.le.trans (by omega))).mpr hv⟩
  exact hE S fits ((T.formal hg hc).special H hdense)

end Laurent

end BeyondBox.FibreFamily
