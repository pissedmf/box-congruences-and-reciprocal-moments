module

public import BeyondBox.Curves.Amplify
public import BeyondBox.Sparse.ScalarSets
public import BoxMoments.Polynomial.Systems

/-!
# Independent copies preserve sparse monomial budgets

The extra sum equation is linear and uses only the existing unit axes.
Every other monomial lives in a single copy.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BoxMoments
open scoped Classical

namespace BeyondBox.Curves

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
  {Λ : Finset (ι → ℕ)} {p k : ℕ} [Fact p.Prime]

def place (r : μ) (e : ι → ℕ) (x : μ × ι) : ℕ := if x.1 = r then e x.2 else 0

def copies (μ : Type*) [Fintype μ] [DecidableEq μ] (Λ : Finset (ι → ℕ)) :=
  univ.biUnion fun r : μ => Λ.image (place r)

omit [DecidableEq ι] in
theorem mem_copies {r : μ} {e : ι → ℕ} (he : e ∈ Λ) : place r e ∈ copies μ Λ :=
  mem_biUnion.mpr ⟨r,mem_univ _,mem_image_of_mem _ he⟩

theorem copy_window (hw : Path.Window Λ) : Path.Window (copies μ Λ) := by
  constructor
  · intro e he f hf
    obtain ⟨r,_,h⟩ := mem_biUnion.mp he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    let g (j : ι) := f (r,j)
    have hg : g ∈ Λ := hw.down _ hd _ fun j => by simpa [g,place] using hf (r,j)
    have hh : f = place r g := by
      funext ⟨s,j⟩
      by_cases hsr : s = r
      · simp [place,hsr,g]
      · have := hf (s,j)
        simp [place,hsr] at this ⊢
        exact this
    rw [hh]
    exact mem_copies hg
  · rintro ⟨r,j⟩
    have hh : Pi.single (r,j) (1:ℕ) = place r (Pi.single j 1) := by
      funext ⟨s,l⟩
      by_cases he : s = r <;> simp [Pi.single_apply,place,he]
    rw [hh]
    exact mem_copies (hw.axes _)

omit [DecidableEq ι] in
theorem copy_fits {L : ι → ℝ} {Q : ℝ} (hf : Path.Fits Λ L Q) :
    Path.Fits (copies μ Λ) (fun z => L z.2) Q := by
  intro e he
  obtain ⟨r,_,h⟩ := mem_biUnion.mp he
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  rw [budget,Fintype.prod_prod_type,prod_eq_single_of_mem r (mem_univ _)]
  · simpa [budget,place] using hf _ hd
  · intro s _ hsr
    simp [place,hsr]

omit [DecidableEq ι] in
theorem supported_iff {R : Type*} [CommRing R] {P : MvPolynomial ι R} :
    BoxMoments.Grid.Supported Λ P ↔ ∀ e ∈ P.support, (fun i => e i) ∈ Λ := by
  constructor
  · intro hs e he
    refine hs (Finsupp.equivFunOnFinite e) ?_
    unfold BoxMoments.Grid.array
    rw [Equiv.symm_apply_apply]
    exact mem_support_iff.mp he
  · intro hs d hd
    exact hs (Finsupp.equivFunOnFinite.symm d) (mem_support_iff.mpr hd)

theorem copy_supported {R : Type*} [CommRing R] {P : MvPolynomial ι R}
    (h : BoxMoments.Grid.Supported Λ P) (r : μ) :
    BoxMoments.Grid.Supported (copies μ Λ) (rename (Prod.mk r) P) := by
  have hin : Function.Injective (Prod.mk r : ι → μ × ι) := fun _ _ he => (Prod.mk.inj he).2
  rw [supported_iff, support_rename_of_injective hin]
  intro e he
  obtain ⟨d,hd,rfl⟩ := mem_image.mp he
  have hh : (fun i => (Finsupp.mapDomain (Prod.mk r) d) i) = place r (fun i => d i) := by
    funext ⟨s,i⟩
    by_cases hsr : s = r
    · subst s
      exact (Finsupp.mapDomain_apply_of_injective hin d i).trans (by simp [place])
    · rw [Finsupp.mapDomain_of_notMem_range d _ (by simpa using Ne.symm hsr)]
      simp [place,hsr]
  rw [hh]
  exact mem_copies (supported_iff.mp h d hd)

end BeyondBox.Curves
