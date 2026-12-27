module

public import BeyondBox.TwistParameters.Integer
public import BeyondBox.TwistParameters.Binding
public import BeyondBox.TwistParameters.SlackFamily

/-!
# Actual finite sets of primitive signed vectors
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.GranvilleTwists
open scoped Classical

namespace BeyondBox.TwistParameters

namespace Arithmetic

variable {V J I Ω : Type*} (U : Arithmetic V)

abbrev Pointwise (U : Arithmetic V) :=
  RadicalBound.Pointwise U.height (fun v => (U.eval v).natAbs) U.n 2

lemma finite_twists (hp : U.Pointwise) (X : ℝ) :
    {v | U.form.twist v ≤ X}.Finite := by
  let T := max 1 X
  have ht : 1 ≤ T := le_max_left _ _
  have hn : 2 * 2 < U.n := lt_of_lt_of_le (by decide : 2 * 2 < 6) U.degree
  have h := U.density.high_tail hp U.size (kernel := fun v => (GranvilleTwists.kernel (U.eval v)).natAbs)
    (m := fun v => squarePart (U.eval v)) (fun _ => natAbs_decomp _) (by decide) hn
    (show (0 : ℝ) < 1 by norm_num)
  refine ((U.box_finite (T ^ ((1 : ℝ) + 1))).union (h.finite T ht)).subset ?_
  intro v hv
  change U.form.twist v ≤ X at hv
  rcases le_or_gt (U.height v) (T ^ ((1 : ℝ) + 1)) with he | he
  · exact Or.inl he
  refine Or.inr ⟨he, ?_⟩
  have h1 : (1 : ℝ) ≤ U.n := by exact_mod_cast le_trans (by decide : 1 ≤ 6) U.degree
  have h2 := Real.rpow_le_rpow_of_exponent_le ht h1
  rw [Real.rpow_one] at h2
  exact hv.trans ((le_max_right _ _).trans h2)

/-- A relation flag may encode any fixed finite list of specializations to
be omitted from each tuple, including failures of independence. -/
def vectors (hp : U.Pointwise) (good : V → J → Prop)
    (u : V → J → I → ℝ) (c X : ℝ) :=
  (U.finite_twists hp X).toFinset.filter fun v =>
    ∃ j, good v j ∧ ∀ i, u v j i ≤ c * log X

lemma mem_vectors (hp : U.Pointwise) (good : V → J → Prop)
    (u : V → J → I → ℝ) (c X : ℝ) (v : V) :
    v ∈ U.vectors hp good u c X ↔
      U.form.twist v ≤ X ∧ ∃ j, good v j ∧ ∀ i, u v j i ≤ c * log X := by
  simp [vectors]

variable {good : V → J → Prop} {u : V → J → I → ℝ} {c β : ℝ}
  {bad : Finset V}

/-- Supply the canonical-height decomposition and a finite set of exceptional
vectors. The membership hypotheses of the binding reduction follow. -/
def binding (hp : U.Pointwise) (D : Degrees J I) (x : V → ℝ) (phase : V → Ω)
    (G : Ω → J → I → ℝ) {B : ℝ} (hb : 0 < β) (hn : β * (U.n : ℝ) ≤ 2)
    (hc : (D.m : ℝ) * β = 4*c) (hh : ∀ v, U.height v ≤ exp (x v))
    (hk : 0 ≤ B) (hG : ∀ ω j i, |G ω j i| ≤ B)
    (he : ∀ v j i, 2 * u v j i = (D.degree j i : ℝ)*x v + G (phase v) j i)
    (hg : ∀ v, v ∉ bad → ∀ j, good v j) :
    Binding Ω U.form D (U.vectors hp good u c) u c β where
  B := B
  x := x
  phase := phase
  G := G
  bad := bad
  exponent := hb
  transition := hn
  binding := hc
  norm := hh
  positive := hk
  bounded := hG
  canonical := he
  necessary := by
    intro X v hv
    obtain ⟨ht, j, _, hj⟩ := (U.mem_vectors _ _ _ _ _ _).mp hv
    exact ⟨ht, j, hj⟩
  sufficient := by
    rintro X v hv ht ⟨j, hj⟩
    exact (U.mem_vectors _ _ _ _ _ _).mpr ⟨ht, j, hg v hv j, hj⟩

/-- For the slack reduction it suffices to control one tuple in the family. -/
def slack (hp : U.Pointwise) (j : J) (D : Strata) (vol : ℝ)
    {m B C : ℝ} (hb : 0 < β) (hn : β * (U.n : ℝ) = 2)
    (hm : 0 < m) (hs : m * β < 4*c) (hc : 0 < C)
    (hh : ∀ v i, 2 * u v j i ≤ m * log (U.height v) + B)
    (hg : ∀ v, v ∉ bad → good v j)
    (hfull : ∀ t : ℕ, D.integral t = D.mass t * (vol * (t : ℝ) ^ (4/(U.n : ℝ))))
    (hregions : ∀ δ : ℝ, 0 < δ → δ ≤ (4*c - m*β)/m → ∀ᶠ X : ℝ in Filter.atTop,
      ∃ A : ℕ → ℝ,
        (∀ s : ℕ, 0 < s → |A s| ≤ D.cap * (s : ℝ) ^ (4/(U.n : ℝ))) ∧
        (∀ t : ℕ, 0 < t →
          |A t - vol * (t : ℝ) ^ (4/(U.n : ℝ))| ≤
            D.cap * (t : ℝ) ^ (4/(U.n : ℝ)) *
              min 1 (ratio U.n (X ^ δ) t ^ (U.n-2))) ∧
        U.form.Tiled β δ X C 8 (fun s v => |(U.eval v : ℝ)| ≤ X * (s : ℝ)^2)
          (fun s t => D.mass t * A s)) :
    SlackFamily U.form (U.vectors hp good u c) (fun v => u v j) c β where
  m := m
  B := B
  C := C
  volume := vol
  bad := bad
  strata := D
  exponent := hb
  transition := hn
  degree := hm
  slack := hs
  cost := hc
  high := U.high hp
  valid := fun _ _ hv => ((U.mem_vectors _ _ _ _ _ _).mp hv).1
  upper := hh
  sufficient := fun _ v hv ht hi => (U.mem_vectors _ _ _ _ _ _).mpr
    ⟨ht, j, hg v hv, hi⟩
  full := hfull
  regions := hregions

end Arithmetic

end BeyondBox.TwistParameters
