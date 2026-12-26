module

public import BeyondBox.Contact.Simultaneous
public import BoxMoments.Dimension.Family

/-!
# Ordinary marks on the modified bundles

The marked digit sections are given in bases, one space for each block.
Each output uses only its own block. Extension across the modification
and the degree facts about saturated lines are the geometric inputs.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Clustered BoxMoments.Dimension BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Contact

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N : ℕ} {S : Site k F α Λ K N} {p : Fin S.s}
  {L : Type} [Field L] {D : Scale L} {f : k →+* L} {y : Variables S.n → L}
  {θ u : ι → ℝ} {v : ℝ} {x : Variables S.n → k}

variable {J : Type*} {θ₀ μ : J → ℝ} {b : ι → J} {ρ : ℝ}

def marks (r : ℝ) := ⌊max 0 r⌋₊ + 1

theorem below (r : ℝ) : r < (marks r : ℝ) := by
  rw [marks,Nat.cast_add,Nat.cast_one]
  exact (le_max_right 0 r).trans_lt (Nat.lt_floor_add_one _)

theorem above (r : ℝ) : (marks r : ℝ) ≤ max 0 r + 1 := by
  rw [marks,Nat.cast_add,Nat.cast_one]
  gcongr
  exact Nat.floor_le (le_max_left _ _)

structure Marked (S : Site k F α Λ K N) (b : ι → J) (θ₀ μ : J → ℝ) where
  dim : J → ℕ
  form : ∀ i, (Fin (dim (b i)) → k) →ₗ[k] (Fin (S.n i) → k)
  extendsToBundle : ∀ j, (Fin (dim j) → k) → Prop
  regular : ∀ j z, (∀ i (h : b i = j) p, N * S.A p < S.m p →
    let u := ∑ l, algebraMap k F (form i (h.symm ▸ z) l) * S.b i l
    u ≠ 0 → θ₀ j * (S.data.residual N p : ℝ) ≤ ((S.point p).ord u : ℝ)) →
    extendsToBundle j z
  lineDegree : ∀ j, (Fin (dim j) → k) → ℝ
  zeros : ∀ j z, z ≠ 0 → extendsToBundle j z → (marks (μ j) : ℝ) ≤ lineDegree j z
  slope : ∀ j z, z ≠ 0 → extendsToBundle j z → lineDegree j z ≤ μ j

namespace Marked

variable (A : Marked S b θ₀ μ)

abbrev Digits := ∀ j, Fin (A.dim j) → k

def project : A.Digits →ₗ[k] (Variables S.n → k) where
  toFun z i := A.form i.1 (z (b i.1)) i.2
  map_add' x y := by ext i; simp
  map_smul' r x := by ext i; simp

theorem zero {z : A.Digits} (h : Deep S (θ₀ ∘ b) (A.project z)) : z = 0 := by
  funext j
  have he : A.extendsToBundle j (z j) := by
    apply A.regular
    intro i hi p ha
    subst j
    exact h i p ha
  change z j = 0
  by_contra hn
  exact (below (μ j)).not_ge ((A.zeros j _ hn he).trans (A.slope j _ hn he))

theorem kernel {z : A.Digits} (h : A.project z = 0) : z = 0 := by
  apply A.zero
  rw [h]
  intro i p _ hn
  exact False.elim (hn (by simp [Site.sections,Poles.value,unpack]))

def measured (hp : ∀ j, 0 ≤ θ₀ j)
    (hu : ∀ e : Λ, Cluster.weight e.val (θ₀ ∘ b) < 1-ρ) : Measured S ρ where
  θ := θ₀ ∘ b
  pos i := hp (b i)
  budget := hu
  W := LinearMap.range A.project
  contact := by
    rintro _ ⟨z,rfl⟩ h
    rw [A.zero h,map_zero]

theorem block (a : ℝ) (z : A.Digits) :
    keep (θ₀ ∘ b) a (A.project z) ∈ LinearMap.range A.project := by
  refine ⟨fun j => if θ₀ j = a then z j else 0,?_⟩
  funext i
  by_cases h : θ₀ (b i.1) = a <;> simp [keep,project,h]

end Marked

end BeyondBox.Contact
