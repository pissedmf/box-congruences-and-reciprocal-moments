module

public import BeyondBox.PlaneDeformation.Chop
public import BoxMoments.MapSpaces.Shared
public import BoxMoments.MapSpaces.Projection

/-!
# Recovering all digit blocks on the unmarked chart
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation

open MvPolynomial MapSpaces Deformations

namespace Digits

variable {D : Index → Type} [∀ i, Fintype (D i)] {Z : Type} [Fintype Z]
  {r q : ℕ} {S : Source} {U : Original S Z (Σ i, D i) r}
  {P : Selection U q} {M : Universal P} {H : S.α →₀ ℕ}

abbrev Axis (U : Original S Z (Σ i, D i) r) (q : ℕ) (i : Index) :=
  Σ j : Fin r, Σ a : D i, Fin ((U.lifted q j).n ⟨i,a⟩)

def extract (U : Original S Z (Σ i, D i) r) (q : ℕ) (x : Fin r → (Σ i, D i) → S.F)
    (i : Index) (v : Axis U q i) :=
  (U.lifted q v.1).vector (x v.1) ⟨i,v.2.1⟩ v.2.2

def delta (U : Original S Z (Σ i, D i) r) (q : ℕ) (x : Fin r → (Σ i, D i) → S.F)
    (i : Index) :=
  extract U q x i - extract U q (fun j a => U.x j a ^ q) i

variable (B : M.Pull H)

/-- A change of coordinates to displacement variables, with one
coordinate space for each projected block across all copies. -/
theorem recover :
    ∃ Y : Variables B.cut.chart.family (Axis U q),
      ∀ z (hz : z ∈ B.cut.chart.family.locus) i,
        Y.point z i = delta U q (M.x ⟨z,hz.1⟩) i := by
  let W := U.lifted q
  let R := B.result.recovery W (fun _ => Set.univ) (fun _ _ _ => Set.mem_univ _)
  choose f hf using fun j => coordinates (R.separate j)
  let Q (i : Index) (v : Axis U q i) := f v.1 ⟨⟨i,v.2.1⟩,v.2.2⟩
  let A := B.cut.chart.family
  let Y (i : Index) (v : Axis U q i) := Q i v - C (eval A.origin (Q i v))
  have ho (i v) : eval A.origin (Y i v) = 0 := by simp [Y]
  have hs (z) (hz : z ∈ A.locus) (i) (v : Axis U q i) :
      eval z (Q i v) = R.sites z v.1 ⟨⟨i,v.2.1⟩,v.2.2⟩ := hf _ _ z hz
  have hq (z) (hz : z ∈ A.locus) (i v) :
      eval z (Q i v) = extract U q (M.x ⟨z,hz.1⟩) i v := by
    rw [hs z hz]
    have he := B.result.at_site W ⟨z,hz.1⟩ v.1
    exact congrFun he ⟨⟨i,v.2.1⟩,v.2.2⟩
  have hfin : {z ∈ A.locus | ∀ i v, eval z (Y i v) = 0}.Finite := by
    apply Set.Subsingleton.finite
    rintro x ⟨hx,h⟩ y ⟨hy,g⟩
    apply R.determine hx hy
    funext j u
    rcases u with ⟨⟨i,a⟩,v⟩
    let l : Axis U q i := ⟨j,a,v⟩
    have h₁ := h i l
    have h₂ := g i l
    dsimp only [Y] at h₁ h₂
    rw [map_sub,eval_C,sub_eq_zero] at h₁ h₂
    exact (hs x hx i l).symm.trans ((h₁.trans h₂.symm).trans (hs y hy i l))
  refine ⟨⟨Y,ho,hfin⟩,fun z hz i => ?_⟩
  funext v
  change eval z (Y i v) = _
  dsimp only [Y]
  rw [map_sub,eval_C,hq z hz,hq A.origin A.mem]
  have he : M.x ⟨A.origin,A.mem.1⟩ = fun j a => U.x j a ^ q :=
    funext (Universal.Pull.initial M)
  rw [he]
  rfl

end Digits

end BeyondBox.PlaneDeformation
