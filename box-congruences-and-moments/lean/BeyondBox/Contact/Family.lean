module

public import BeyondBox.Contact.Marks

/-!
# Dimension bound on the affine deformation space

Finite fibres are required on the original digit variations. The marked
spaces turn this into finite fibres over all projected outputs.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BoxMoments Clustered Dimension Normalization
open scoped Classical

namespace BeyondBox.Contact

variable {k : Type} [Field k] [IsAlgClosed k]
  {F α ι J : Type*} [Field F] [Algebra k F] [Fintype ι] [DecidableEq ι]
  {Λ : Finset (ι → ℕ)} {K N r : ℕ} {ρ : ℚ} {θ μ : J → ℝ} {b : ι → J}
  {S : Fin r → Site k F α Λ K N}

structure Motion (S : Fin r → Site k F α Λ K N) (b : ι → J) (θ μ : J → ℝ) where
  D : Family k
  A : ∀ j, Marked (S j) b θ μ
  δ : ∀ j, (Fin D.vars → k) → (A j).Digits
  coord : Coordinates (Fin D.vars) S
  origin : ∀ j, eval D.origin ∘ coord j = (S j).initial
  test : ∀ z ∈ D.locus, ∀ j, eval z ∘ coord j ∈ (S j).locus
  affine : ∀ z ∈ D.locus, ∀ j,
    eval z ∘ center D.origin (coord j) = (A j).project (δ j z)
  finite : {z ∈ D.locus | ∀ j, δ j z = 0}.Finite

theorem Motion.height (T : Motion S b θ μ) (hΛ : Path.Window Λ)
    (hd : 0 < Cluster.degree Λ) (hk : 0 < K) (hr : 0 < ρ)
    (P : Cluster.Precision Λ K ρ N) (hp : ∀ j, 0 ≤ θ j)
    (hu : ∀ e : Λ, Cluster.weight e.val (θ ∘ b) < 1 - ρ) :
    T.D.dimension ≤ ((T.D.count + ∑ j, expense (S j) : ℕ) : ℕ∞) := by
  rw [Nat.cast_add,← Fintype.card_fin T.D.count]
  refine Contact.simultaneous hΛ hd hk hr P (fun j => (T.A j).measured hp hu)
    T.D.through T.D.equations T.D.fixed T.coord T.origin
    (fun z hz he => T.test z ⟨hz,he⟩) ?_ ?_
  · intro z hz he j a
    rw [T.affine z ⟨hz,he⟩ j]
    exact (T.A j).block _ _
  apply T.finite.subset
  rintro z ⟨hz,he,hb⟩
  refine ⟨⟨hz,he⟩,fun j => (T.A j).kernel ?_⟩
  rw [← T.affine z ⟨hz,he⟩ j]
  funext v
  simp [center,hb]

theorem Motion.bound (T : Motion S b θ μ) (hΛ : Path.Window Λ)
    (hd : 0 < Cluster.degree Λ) (hk : 0 < K) (hr : 0 < ρ)
    (P : Cluster.Precision Λ K ρ N) (hp : ∀ j, 0 ≤ θ j)
    (hu : ∀ e : Λ, Cluster.weight e.val (θ ∘ b) < 1 - ρ)
    {δ f : ℝ} {s m : ℕ} (hrate : Cluster.rate K ≤ δ)
    (ht : ∀ j, (S j).data.total = f) (hs : ∀ j, (S j).s ≤ s)
    (hm : (m:ℕ∞) ≤ T.D.dimension) :
    (m:ℝ) ≤ T.D.count + r * (Fintype.card ι : ℝ) * (δ*f + s) := by
  have hx := ENat.natCast_le_natCast.mp (hm.trans (T.height hΛ hd hk hr P hp hu))
  have hx' : (m:ℝ) ≤ ((T.D.count + ∑ j, expense (S j) : ℕ) : ℝ) := by exact_mod_cast hx
  rw [Nat.cast_add,Nat.cast_sum] at hx'
  refine hx'.trans (add_le_add_right ?_ _)
  conv_rhs => rw [mul_assoc,← nsmul_eq_mul,← Fintype.card_fin r,← card_univ,← sum_const]
  refine sum_le_sum fun j _ => ((S j).expense_bound hk hrate).trans ?_
  rw [ht]
  gcongr
  exact hs j

end BeyondBox.Contact
