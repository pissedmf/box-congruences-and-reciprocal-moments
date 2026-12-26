module

public import BeyondBox.Sparse.Sets

/-!
# Recovery of the scalar comparison used by the box library

A scalar measurement is represented as a one-coordinate block. The path
condition is the original library's geometric path condition, including
its quantifier over the algebraic closure.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.Sparse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {p : ℕ} [Fact p.Prime] {S : ι → Finset ℤ} {Λ : Finset (ι → ℕ)}

abbrev Singles (ι : Type*) (_ : ι) := Unit

def embed (p : ℕ) (x : ι → ℤ) : Values (Singles ι) p := fun i _ => x i

def singleSets (p : ℕ) (S : ι → Finset ℤ) : Sets (Singles ι) p :=
  fun i => (S i).image (fun (x : ℤ) _ => (x : ZMod p))

def scalarFamily (Λ : Finset (ι → ℕ)) : Family (Singles ι) :=
  fun p _ R => ∃ F : Path.Systems ι p, ∀ k y,
    R k y ↔ ∃ x, embed p x = y ∧ Path.Good Λ F k x

omit [DecidableEq ι] in
theorem scalar_mono : Decreasing (scalarFamily Λ) := by
  intro p hp R hR k l hkl y hy
  obtain ⟨F,hF⟩ := hR
  obtain ⟨x,rfl,hs,hr⟩ := (hF _ _).mp hy
  refine (hF _ _).mpr ⟨x,rfl,hs,?_⟩
  intro q hq hd u hu
  exact hr q hd u fun i => (hu i).trans hkl

omit [Fintype ι] [DecidableEq ι] in
theorem embed_one (hi : ∀ i, Set.InjOn (fun x : ℤ => (x : ZMod p)) (S i)) (i : ι) :
    Set.InjOn (fun x : ℤ => fun _ : Unit => (x : ZMod p)) (S i) := by
  intro x hx y hy h
  exact hi i hx hy (congrFun h ())

theorem embedded {E : Finset (ι → ℤ)} (he : E ⊆ box S)
    (hi : ∀ i, Set.InjOn (fun x : ℤ => (x : ZMod p)) (S i)) :
    Set.InjOn (embed (ι := ι) p) ↑E ∧ E.image (embed p) ⊆ Fintype.piFinset (singleSets p S) := by
  constructor
  · intro x hx y hy h
    exact funext fun i => embed_one hi i (mem_box.mp (he hx) i) (mem_box.mp (he hy) i)
      (congrFun h i)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ (mem_box.mp (he hx) i)

theorem single_size (hi : ∀ i, Set.InjOn (fun x : ℤ => (x : ZMod p)) (S i)) :
    size (singleSets p S) = (box S).card := by
  rw [card_box, Nat.cast_prod]
  exact prod_congr rfl fun i _ => congrArg Nat.cast (card_image_iff.mpr (embed_one hi i))

omit [DecidableEq ι] in
theorem single_shape (hi : ∀ i, Set.InjOn (fun x : ℤ => (x : ZMod p)) (S i)) (θ : ι → ℝ) :
    shape (singleSets p S) θ = ∏ i, phi (S i) (fun x => (x : ZMod p)) (θ i) := by
  apply prod_congr rfl
  intro i _
  exact (phi_image _ _ (embed_one hi i) _).trans (phi_equiv _ (fun x : ℤ => (x : ZMod p))
    _ (AddEquiv.funUnique Unit (ZMod p)).symm)

theorem comparison {ε A : ℝ} {C : ι → ℝ} {k : ℕ}
    (hA : 0 ≤ A) (he : 0 ≤ ε) (hc : ∀ i, 0 ≤ C i)
    (hb : GridEstimate D (scalarFamily Λ) Λ ε k A (fun _ _ => True))
    (h : Enclosure D (singleSets p S) C)
    (hs : ∀ i, (S i).Nonempty)
    (hi : ∀ i, Set.InjOn (fun x : ℤ => (x : ZMod p)) (S i)) :
    Comparison p S Λ k (A * overhead D C ε * (box S).card ^ ε) := by
  intro θ ht F E hE hr
  have hne (i : ι) : (singleSets p S i).Nonempty := (hs i).image _
  let R (k : ℕ) (y : Values (Singles ι) p) := ∃ x, embed p x = y ∧ Path.Good Λ F k x
  have hR : scalarFamily Λ p R := ⟨F, fun _ _ => Iff.rfl⟩
  obtain ⟨hin,hsub⟩ := embedded hE hi
  have hl : ∀ y ∈ E.image (embed p), R k y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨x,rfl,hr x hx⟩
  have h' := sets hA he hc hb h hne hR _ hsub hl ht
  rwa [card_image_iff.mpr hin, single_size hi, single_shape hi] at h'

end BeyondBox.Sparse
