module

public import BeyondBox.NewDiscriminant.Bounds
public import BeyondBox.NewDiscriminant.Comparison
public import BeyondBox.NewDiscriminant.Cover
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# One torsor and the uniform logarithmic height cutoff
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BeyondBox.NewDiscriminant

section

open Finset Filter

/-- Closed supports, with their rational points recorded in a common universe.
For a non-geometrically-integral component the exceptional set may be the
whole component on rational points, by intersection with a distinct conjugate. -/
structure Strata (P : Type) where
  Y : Type
  dimension : Y → ℕ
  points : Y → Set P
  integral : Y → Prop
  generic : Y → Filter P
  top : Y
  all : ∀ x, x ∈ points top
  finite : ∀ y, dimension y = 0 → (points y).Finite
  smaller : ∀ y, 0 < dimension y → ∀ S : Set P, (integral y → S ∈ generic y) →
    ∃ F : Finset Y, (∀ t ∈ F, dimension t < dimension y) ∧
      ∀ x ∈ points y, x ∉ S → ∃ t ∈ F, x ∈ points t

variable {P : Type}

/-- A different open and a different constant are allowed for every
positive-dimensional integral support. -/
theorem Strata.bound (S : Strata P) (g : P → ℝ)
    (h : ∀ y, 0 < S.dimension y → S.integral y →
      ∃ C : ℝ, ∀ᶠ x in S.generic y, g x ≤ C) :
    ∃ C : ℝ, ∀ x, g x ≤ C := by
  suffices H : ∀ m y, S.dimension y = m → ∃ C : ℝ, ∀ x ∈ S.points y, g x ≤ C by
    obtain ⟨C,hC⟩ := H _ S.top rfl
    exact ⟨C,fun x => hC x (S.all x)⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro y hy
    by_cases hz : S.dimension y = 0
    · obtain ⟨C,hC⟩ := ((S.finite y hz).image g).bddAbove
      exact ⟨C,fun x hx => hC (Set.mem_image_of_mem g hx)⟩
    have hp := Nat.pos_of_ne_zero hz
    have hop : ∃ C : ℝ, S.integral y → ∀ᶠ x in S.generic y, g x ≤ C := by
      by_cases hi : S.integral y
      · obtain ⟨C,hC⟩ := h y hp hi
        exact ⟨C,fun _ => hC⟩
      exact ⟨0,fun hh => (hi hh).elim⟩
    obtain ⟨C,hC⟩ := hop
    obtain ⟨F,hF,cover⟩ := S.smaller y hp {x | g x ≤ C} hC
    choose B hB using fun t : F => ih _ ((hF _ t.property).trans_eq hy) t.val rfl
    refine ⟨max 0 C + ∑ t : F, max 0 (B t),fun x hx => ?_⟩
    by_cases h₁ : g x ≤ C
    · exact (h₁.trans (le_max_right _ _)).trans
        (le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_left _ _))
    obtain ⟨t,ht,hm⟩ := cover x hx h₁
    have hh := single_le_sum (f := fun u : F => max 0 (B u))
      (fun _ _ => le_max_left _ _) (mem_univ (⟨t,ht⟩ : F))
    exact ((hB ⟨t,ht⟩ x hm).trans ((le_max_right _ _).trans hh)).trans
      (le_add_of_nonneg_left (le_max_left _ _))

end

section

open Finset Filter BoxMoments BoxMoments.Geometry

variable {P G : Type} [Group G] {n r : ℕ} {pairs : FixedPair → Prop}
  {ind : G → ℕ} {disc : P → ℕ} {h : P → ℝ} {l : Filter P} {b : ℝ}

/-- Geometric presentations on a fixed integral support of positive dimension.
The projective embedding is chosen before the original boundary, which
is itself fixed before the depth of separation is determined. -/
structure Single (pairs : FixedPair → Prop) (ind : G → ℕ) (n r : ℕ) (disc : P → ℕ)
    (h : P → ℝ) (l : Filter P) where
  projective : P → ℝ
  slope : ℝ
  positive : 0 < slope
  constant : ℝ
  embedding : ∀ᶠ x in l, projective x ≤ slope * h x + constant
  O : Boundary P l projective
  resolve : ∀ T f, Contact.Route O.labels T f →
    ∃ R : Model pairs ind (fun x (_ : Fin 1) => disc x) O T f,
      Nonempty (Cover 1 n r 0 0 0 (fun z => R.Y.hKD (R.lift z))
        R.correction.effective.height 0 0 0 (fun z _ => h (R.base z)))

variable [Fintype G]

theorem Single.generic_cutoff (S : Single pairs ind n r disc h l)
    (V : Truncated (FixedPair.dataOf pairs)) (hb : IndexBound ind b)
    (hn : 0 < n) (hr : 0 < r) (hd : ∀ x, 0 < disc x) :
    ∃ C : ℝ, ∀ᶠ x in l, h x / (1 + Real.log (disc x)) ≤ C := by
  let a := (r : ℝ) / n
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨ρ,hρ,hsmall⟩ := exists_between (div_pos ha S.positive)
  have hc := sub_pos.mpr ((lt_div_iff₀ S.positive).mp hsmall)
  obtain ⟨M,T,f,hM,hm,route,sep⟩ := S.O.prepare hρ
  obtain ⟨R,⟨cover⟩⟩ := S.resolve T f route
  obtain ⟨B,hB⟩ := R.compare V hb hρ hM hm sep none
  obtain ⟨D,hD⟩ := cover.lower hn
  let A := max b (B + D + ρ * S.constant)
  refine ⟨A / (a - ρ * S.slope),?_⟩
  filter_upwards [hB,S.embedding] with x hx he
  obtain ⟨z,hz,hu⟩ := hx
  have hu' : R.canonical z ≤ b * Real.log (disc x) + ρ * S.projective x + B := by
    have hel : Eligible none (fun _ : Fin 1 => disc x) :=
      ⟨fun _ => hd x,by simp⟩
    simpa [charge] using hu hel
  have hl : a * h x ≤ R.canonical z + D := by
    simpa [a,Model.canonical] using hD z (h x) (fun _ => by rw [hz])
  have hlog : 0 ≤ Real.log (disc x : ℝ) := Real.log_nonneg (by exact_mod_cast hd x)
  rw [div_le_div_iff₀ (by positivity : 0 < 1 + Real.log (disc x : ℝ)) hc]
  have hcost : B + D + ρ * S.constant ≤ A := le_max_right _ _
  have hdisc := mul_le_mul_of_nonneg_right (show b ≤ A from le_max_left _ _) hlog
  linarith only [hu',hl,mul_le_mul_of_nonneg_left he hρ.le,hcost,hdisc]

/-- Uniformity over all strata and all fields, with no bound on the degree
of the lifts in the Vojta hypothesis beyond degree one. -/
theorem cutoff (S : Strata P)
    (models : ∀ y, 0 < S.dimension y → S.integral y →
      Nonempty (Single pairs ind n (S.dimension y) disc h (S.generic y)))
    (V : Truncated (FixedPair.dataOf pairs)) (hb : IndexBound ind b)
    (hn : 0 < n) (hd : ∀ x, 0 < disc x) : HeightCutoff disc h := by
  obtain ⟨C,hC⟩ := S.bound (fun x => h x / (1 + Real.log (disc x))) (by
    intro y hr hi
    obtain ⟨M⟩ := models y hr hi
    exact M.generic_cutoff V hb hn hr hd)
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun x => ?_⟩
  have hlog : 0 ≤ Real.log (disc x : ℝ) := Real.log_nonneg (by exact_mod_cast hd x)
  exact (div_le_iff₀ (by positivity : 0 < 1 + Real.log (disc x : ℝ))).mp
    ((hC x).trans (le_max_left C 1))

end

end BeyondBox.NewDiscriminant
