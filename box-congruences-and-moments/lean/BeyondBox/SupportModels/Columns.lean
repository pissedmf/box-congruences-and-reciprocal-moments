module

public import BeyondBox.SupportModels.Base

/-!
# Integral local frames and saturated line degrees
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

section Integral

namespace Modification

open Contact

variable {k F α ι J : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N : ℕ}
  {b : ι → J} {θ μ : J → ℝ} {n : J → ℕ}
  {S : Clustered.Site k F α Λ K N}

/-- The auxiliary block need not be invertible at a boundary point.
An integral matrix is enough to transfer simultaneous vanishing. -/
theorem integral {I : Type*} [Fintype I] (P : Poles.Place k F)
    {u y : F} (hu : u ≠ 0) (hy : y ≠ 0) (a x : I → F)
    (ha : ∀ i, 0 ≤ P.v (a i))
    (hx : ∀ i, x i ≠ 0 → P.ord u ≤ P.ord (x i))
    (he : u*y = ∑ i, a i * x i) : 0 ≤ P.ord y := by
  have h (t : Finset I) : (P.ord u : WithTop ℤ) ≤ P.v (∑ i ∈ t, a i * x i) := by
    induction t using Finset.induction_on with
    | empty => rw [sum_empty,P.v.map_zero]; exact le_top
    | @insert i t hi ih =>
      rw [sum_insert hi]
      apply P.v.map_le_add _ ih
      rw [P.v.map_mul]
      refine le_add_of_nonneg_of_le (ha i) ?_
      by_cases hz : x i = 0
      · rw [hz,P.v.map_zero]; exact le_top
      rw [← P.coe hz,WithTop.coe_le_coe]
      exact hx i hz
  have hh := h univ
  rw [← he,← P.coe (mul_ne_zero hu hy),WithTop.coe_le_coe,P.mul hu hy] at hh
  omega

/-- The least order of the nonzero coordinates of a rational vector in
a local frame. -/
def least {r : ℕ} (P : Poles.Place k F) (x : Fin r → F) :=
  let t := univ.filter fun i => x i ≠ 0
  if h : t.Nonempty then t.inf' h (fun i => P.ord (x i)) else 0

theorem lower {r : ℕ} (P : Poles.Place k F) (x : Fin r → F)
    (hx : ∃ i, x i ≠ 0) {m : ℤ} (h : ∀ i, x i ≠ 0 → m ≤ P.ord (x i)) :
    m ≤ least P x := by
  obtain ⟨i,hi⟩ := hx
  have hn : (univ.filter fun i => x i ≠ 0).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  simp only [least,dite_eq_left hn]
  exact le_inf' _ _ fun _ h' => h _ (mem_filter.mp h').2

/-- A frame description of marked digit sections as rational sections of
the modified bundle. The rank includes the auxiliary columns. -/
structure Columns (S : Clustered.Site k F α Λ K N) (b : ι → J) (n : J → ℕ) where
  dim : J → ℕ
  form : ∀ i, (Fin (dim (b i)) → k) →ₗ[k] (Fin (S.n i) → k)
  row : ∀ j, (Fin (dim j) → k) → α → Fin (n j) → F
  active : ∀ j z, z ≠ 0 → ∀ p, ∃ i, row j z p i ≠ 0
  support : ∀ j, (Fin (dim j) → k) → Finset α
  outside : ∀ j z p, p ∉ support j z → least (S.curve.place p) (row j z p) = 0

namespace Columns

variable (A : Columns S b n)

def degree (j : J) (z : Fin (A.dim j) → k) :=
  ∑ p ∈ A.support j z, least (S.curve.place p) (A.row j z p)

def output (j : J) (z : Fin (A.dim j) → k) (i : {i // b i = j}) :=
  ∑ l, algebraMap k F (A.form i.val (i.property.symm ▸ z) l) * S.b i.val l

def regular (j : J) (z : Fin (A.dim j) → k) :=
  ∀ p l, A.row j z p l ≠ 0 → 0 ≤ (S.curve.place p).ord (A.row j z p l)

end Columns

end Modification

end Integral

section Modified

namespace Modification

open Contact

variable {k F α ι J : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N : ℕ}
  {b : ι → J} {θ μ : J → ℝ} {n : J → ℕ}
  {S : Clustered.Site k F α Λ K N}

/-- In a split frame, coordinates in the quotient are divided by a
local equation. Coordinates in the kernel are already integral. -/
structure Split (S : Clustered.Site k F α Λ K N) (b : ι → J) (n : J → ℕ)
    (θ μ : J → ℝ) (amount : Fin S.s → ℕ) extends Columns S b n where
  index : ∀ j, Fin (marks (μ j)) ↪ α
  zero : ∀ j z i l, row j z (index j i) l ≠ 0 →
    1 ≤ (S.curve.place (index j i)).ord (row j z (index j i) l)
  bound : ∀ j z, z ≠ 0 → (toColumns.degree j z:ℝ) ≤ μ j
  split : ∀ j z p l, row j z p l ≠ 0 →
    0 ≤ (S.curve.place p).ord (row j z p l) ∨
      ∃ i, S.q i = p ∧ 0 < amount i ∧ ∃ u : F, u ≠ 0 ∧
        ((S.point i).ord u:ℝ) = θ j * (amount i:ℝ) ∧
        ∃ a : {i // b i = j} → F, (∀ t, 0 ≤ (S.point i).v (a t)) ∧
          u * row j z p l = ∑ t, a t * toColumns.output j z t

namespace Split

variable (A : Split S b n θ μ (S.data.residual N)) (j : J) (z : Fin (A.dim j) → k)

theorem extend (h : ∀ i (hi : b i = j) p, N * S.A p < S.m p →
    let u := ∑ l, algebraMap k F (A.form i (hi.symm ▸ z) l) * S.b i l
    u ≠ 0 → θ j * (S.data.residual N p : ℝ) ≤ ((S.point p).ord u : ℝ)) :
    A.toColumns.regular j z := by
  intro p l hl
  obtain h' | ⟨i,rfl,hp,u,hu,he,a,ha,h'⟩ := A.split j z p l hl
  · exact h'
  refine integral (S.point i) hu hl a (A.toColumns.output j z) ha ?_ h'
  intro t ht
  change 0 < S.m i - N * S.A i at hp
  have hh := h t.val t.property i (by omega) ht
  rw [← he] at hh
  exact_mod_cast hh

theorem zeros (hz : z ≠ 0) (h : A.toColumns.regular j z) :
    (marks (μ j):ℝ) ≤ A.toColumns.degree j z := by
  let f := fun p => least (S.curve.place p) (A.row j z p)
  have h₁ (p) : 0 ≤ f p := lower _ _ (A.active j z hz p) (h p)
  have h₂ (i) : 1 ≤ f (A.index j i) := lower _ _ (A.active j z hz _) (A.zero j z i)
  have hs : univ.image (A.index j) ⊆ A.support j z := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    by_contra hn
    exact (show (0:ℤ) < f (A.index j i) from h₂ i).ne (A.outside j z _ hn).symm
  have H : (marks (μ j):ℤ) ≤ A.toColumns.degree j z := calc
    _ = ∑ _ : Fin (marks (μ j)), (1:ℤ) := by simp
    _ ≤ ∑ i, f (A.index j i) := sum_le_sum fun i _ => h₂ i
    _ = ∑ p ∈ univ.image (A.index j), f p := (sum_image (A.index j).injective.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => h₁ p)
  exact_mod_cast H

def marked : Marked S b θ μ where
  dim := A.dim
  form := A.form
  extendsToBundle := A.toColumns.regular
  regular := A.extend
  lineDegree j z := A.toColumns.degree j z
  zeros := A.zeros
  slope j z hz _ := A.bound j z hz

end Split

end Modification

end Modified

end BeyondBox.SupportModels
