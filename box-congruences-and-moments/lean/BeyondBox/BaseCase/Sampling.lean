module

public import BeyondBox.BaseCase.Realization

/-!
# Sampling on the support at one auxiliary prime

Use the Retained.sample theorem of the Box library, with matrix entries,
offsets and polynomial coefficients all free before reduction.
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments BeyondBox.Sparse BeyondBox.Height
open scoped Classical

namespace BeyondBox.BaseCase

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (W j)]
  {Λ : Finset (J → ℕ)} {θ : J → ℝ} {F : Family W} {K N d r : ℕ} {α δ σ C : ℝ}
  {p : ℕ} [Fact p.Prime]

namespace Layout

variable (L : Layout ι W Λ)

open Asymptotic Geometry Support

variable {X : Inputs D W} {pairs : Datum → Prop} {E : Sites (Σ j, D j)}

structure Accepted (F : Family W) (K : ℕ) (X : Inputs D W) (E : Sites (Σ j, D j)) where
  R : ∀ i, ℕ → Values W (X.S.N i) → Prop
  member : ∀ i, F (X.S.N i) (R i)
  grid : ∀ i, ∀ x ∈ E i, unflatten D x ∈ productGrid (X.g i)
  solves : ∀ i, ∀ x ∈ E i, R i K (observe (X.a i) (X.start i) (unflatten D x))

omit [∀ j, Fintype (W j)] in
theorem Accepted.bounded (A : Accepted F K X E) : Bounded X.S E := by
  refine ⟨1,Eventually.of_forall fun i x hx j => ?_⟩
  have h := Fintype.mem_piFinset.mp (A.grid i x hx) j.1
  obtain ⟨h₀,h₁⟩ := (Widths.mem_grid _ _).mp h j.2
  change 0 ≤ x j at h₀
  change x j < ((X.g i j.1).side j.2:ℤ) at h₁
  rw [pow_one]
  have := X.size i j.1 j.2
  omega

theorem sampling (h : L.Presents F) (A : Accepted F K X E)
    (T : Retained X.S (Σ j, D j) σ) (hT : Within T.T E)
    {G : L.Data pairs X θ K N r δ σ C} (hG : L.Realizes T.V G) : G.generic.NeBot := by
  choose c hc using fun i => L.valid h (X.a i) (X.start i) (A.member i) K
  let D₀ : Coefficients X.S (L.Slots D) 1 :=
    ⟨X.S.N,fun i => L.record (X.a i) (X.start i) (c i),Eventually.of_forall fun i =>
      ⟨Nat.lt_trans Nat.one_pos (X.S.large i),by simp⟩⟩
  apply forall_mem_nonempty_iff_neBot.mp
  intro s hs
  obtain ⟨O,ho⟩ := hG (fun z => z ∈ s) hs
  obtain ⟨i,⟨⟨p,x,q,hx,hp,hm,hq,hu⟩,ht⟩,ho'⟩ :=
    (((T.sample D₀ (empty _ _) O).and hT).and ho).exists
  obtain ⟨z,_,hz⟩ := ho' p x q hx hp hu ⟨c i,hq⟩
    (fun j => A.grid i _ (ht (hm j)))
    (fun j => hc i q hq _ (A.solves i _ (ht (hm j))))
  exact ⟨z,hz⟩

end Layout

end BeyondBox.BaseCase
