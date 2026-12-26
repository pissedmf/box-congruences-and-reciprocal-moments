module

public import BeyondBox.Joint.Identity

/-!
# A residue-field pivot calculation in the presence of auxiliary coordinates
-/

@[expose] public section

noncomputable section

open Finset Matrix IsLocalRing
open scoped Classical

namespace BeyondBox.Joint

variable {R I J : Type*} [CommRing R] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

variable [IsLocalRing R] {p : ℕ} [Fact p.Prime] {W : Type*} [Fintype W]

/-- Every vector in the output subgroup lifts to the integral lattice.
No independent vectors have to be chosen in advance. -/
def Lifts (T : AddSubgroup (W → ZMod p)) (A : Matrix W I R)
    (f : ZMod p →+* ResidueField R) :=
  ∀ v ∈ T, ∃ x : I → R, ∀ i, residue R ((A *ᵥ x) i) = f (v i)

omit [DecidableEq I] in
theorem minor (X : Matrix J I R) (Y : Matrix I J R)
    (h : ∀ i j, residue R ((X*Y) i j) = 0 ↔ i ≠ j) : IsUnit (X*Y).det := by
  rw [← residue_ne_zero_iff_isUnit,RingHom.map_det]
  have he : (residue R).mapMatrix (X*Y) = diagonal (fun i => residue R ((X*Y) i i)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    simp [diagonal,hij,(h i j).mpr hij]
  rw [he,det_diagonal]
  exact prod_ne_zero_iff.mpr (fun i _ => by simp [h])

theorem divides (T : AddSubgroup (W → ZMod p)) (A : Matrix W I R)
    {f : ZMod p →+* ResidueField R} (h : Lifts T A f)
    (M : Matrix I I R) (π : R) (hm : ∀ i j, π ∣ (A*M) i j) :
    ∃ r : ℕ, Nat.card T ≤ p^r ∧ π^r ∣ M.det := by
  obtain ⟨S,hs,hv⟩ := Pivots.minimal T
  let g (v : T) (i : S) := v.val i
  have hg : Function.Injective g := by
    intro x y hx
    exact Subtype.ext (sub_eq_zero.mp (hs _ (T.sub_mem x.property y.property)
      (fun i hi => sub_eq_zero.mpr (congrFun hx ⟨i,hi⟩))))
  refine ⟨Fintype.card S,?_,?_⟩
  · simpa [Nat.card_fun,Nat.card_zmod] using Nat.card_le_card_of_injective _ hg
  choose v ht hn hz using fun i : S => hv i i.property
  choose x hx using fun i => h (v i) (ht i)
  let X := A.submatrix ((↑) : S → W) id
  let Y := Matrix.of fun j (i : S) => x i j
  apply joint M X Y π (fun i j => hm i.val j)
  apply minor
  intro i j
  change residue R ((A *ᵥ x j) i) = 0 ↔ _
  rw [hx,map_eq_zero_iff f f.injective]
  constructor
  · rintro he rfl
    exact hn i he
  exact fun hij => hz j i i.property (fun e => hij (Subtype.ext e))

end BeyondBox.Joint
