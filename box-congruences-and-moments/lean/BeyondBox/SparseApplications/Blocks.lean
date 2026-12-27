module

public import BeyondBox.SparseApplications.Linear
public import BeyondBox.BaseCase.Structured

/-!
# Copied block layouts preserve the monomial budget
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse BeyondBox.BaseCase BeyondBox.Curves
open scoped Classical

namespace BeyondBox.SparseApplications

namespace Weighted

variable {ι μ J : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
  [Fintype J] [DecidableEq J] {W : J → Type*} [∀ j, Fintype (W j)]
  {Λ : Finset (J → ℕ)} {θ : J → ℝ} {p : ℕ} [Fact p.Prime]

abbrev repeatBlock (μ : Type*) (W : J → Type*) (v : μ × J) := W v.2

omit [Fintype ι] [DecidableEq ι] [DecidableEq J] [∀ j, Fintype (W j)] in
theorem weights (h : Admissible Λ θ) : Admissible (copies μ Λ) (fun v => θ v.2) := by
  refine ⟨fun _ => h.1 _,?_⟩
  intro e he
  obtain ⟨r,_,h'⟩ := mem_biUnion.mp he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h'
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem r (mem_univ _)]
  · simpa [place] using h.2 a ha
  intro i _ hi
  simp [place,hi]

omit [DecidableEq ι] [Fintype J] [∀ j, Fintype (W j)] in
theorem degrees (r : μ) (b : ι → J) (a : ι → ℕ) :
    blockDegrees (fun x : μ × ι => (x.1,b x.2)) (place r a) =
      place r (blockDegrees b a) := by
  funext v
  rw [blockDegrees,Fintype.sum_prod_type,sum_eq_single_of_mem r (mem_univ _)]
  · by_cases h : v.1 = r
    · subst r
      rcases v with ⟨i,j⟩
      simp [place,blockDegrees]
    rcases v with ⟨i,j⟩
    have hh : r ≠ i := Ne.symm h
    simp [place,hh,hh.symm]
  intro i _ hi
  simp [place,hi]

def layout (μ : Type*) [Fintype μ] [DecidableEq μ] (L : Layout ι W Λ) :
    Layout (μ × ι) (repeatBlock μ W) (copies μ Λ) where
  b x := (x.1,L.b x.2)
  row x := L.row x.2
  all := by
    constructor
    · rintro ⟨r,i⟩ ⟨s,j⟩ h
      have hrs : r = s := congrArg (fun z : Σ v, repeatBlock μ W v => z.1.1) h
      have hij : i = j := L.all.1
        (congrArg (fun z : Σ v, repeatBlock μ W v => (⟨z.1.2,z.2⟩ : Σ j, W j)) h)
      exact Prod.ext hrs hij
    rintro ⟨⟨r,j⟩,w⟩
    obtain ⟨i,hi⟩ := L.all.2 ⟨j,w⟩
    exact ⟨(r,i),congrArg (fun z : Σ j, W j =>
      (⟨(r,z.1),z.2⟩ : Σ v, repeatBlock μ W v)) hi⟩
  Γ := copies μ L.Γ
  window := copy_window L.window
  support := by
    intro e he
    obtain ⟨r,_,h⟩ := mem_biUnion.mp he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    rw [degrees]
    exact mem_copies (L.support _ ha)

omit [Fintype J] [Fact p.Prime] [∀ j, Fintype (W j)] in
theorem read_injective (L : Layout ι W Λ) : Function.Injective (L.read (p := p)) := by
  intro x y h
  have hh (z : Σ j, W j) : x z.1 z.2 = y z.1 z.2 := by
    obtain ⟨i,rfl⟩ := L.all.2 z
    exact congrFun h i
  exact funext fun j => funext fun w => hh ⟨j,w⟩

def functional (L : Layout ι W Λ) (c : ι → ZMod p) : Values W p →+ ZMod p where
  toFun y := form c (L.read y)
  map_zero' := by simp [form,Layout.read]
  map_add' x y := by simp [form,Layout.read,mul_add,sum_add_distrib]

/-- The only rigid-tuple estimate used below. It allows labelled
points, so distinct digits with the same image are counted separately. -/
def TupleBound {α : Type*} (Γ : Finset (ι → ℕ)) (k e : ℕ) (z : α → ι → ZMod p)
    (B : ℝ) : Prop :=
  ∀ Q : Equations (Fin e × ι) p, (∀ P ∈ Q, BoxMoments.Grid.Supported (copies (Fin e) Γ) P) →
    ∀ T : Finset (Fin e → α),
      (∀ v ∈ T, Root Q (tuple z v) ∧ Rigid Q k (tuple z v)) →
      (T.card : ℝ) ≤ B^e

omit [Fintype J] [DecidableEq J] [∀ j, Fintype (W j)] in
theorem slices [Nonempty ι] {α : Type*} {k n : ℕ} {B : ℝ} {Γ : Finset (ι → ℕ)}
    {z : α → ι → ZMod p} {F : Equations ι p} {P : ι → Poly p}
    {u : α → Closure p} (hw : Path.Window Γ)
    (hf : ∀ Q ∈ F, BoxMoments.Grid.Supported Γ Q)
    (hp : Parametrized F k z u P) (hm : ∃ i, 0 < (P i).natDegree)
    (ht : TupleBound Γ k (n+1) z B) (c : ι → ZMod p) :
    Slices (polynomial c P) k (n+1) u (form c ∘ z) (B^(n+1)) := by
  intro y T hT he
  refine ht (system _ F c y) (supported hw hf) T (fun v hv => ⟨?_,rigid hp hm (he v hv)⟩)
  exact root (fun r => hp.root (v r)) (hT v hv)

end Weighted

end BeyondBox.SparseApplications
