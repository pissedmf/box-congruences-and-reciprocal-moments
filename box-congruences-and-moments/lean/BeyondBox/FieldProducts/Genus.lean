module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-!
# Solvable factors and the genus-zero trace obstruction
-/

@[expose] public section

noncomputable section

open Function
open scoped Classical

namespace BeyondBox.FieldProducts

/-- The last nontrivial derived subgroup of a solvable nontrivial group. -/
theorem last_derived {G : Type*} [Group G] [Nontrivial G] (hs : Group.IsSolvable G) :
    ∃ H : Subgroup G, H.Normal ∧ H ≠ ⊥ ∧ ⁅H, H⁆ = ⊥ := by
  obtain ⟨n, hn⟩ := hs.solvable
  induction n with
  | zero => exact (top_ne_bot (show (⊤ : Subgroup G) = ⊥ from hn)).elim
  | succ n ih =>
    by_cases h : Subgroup.derivedSeries G n = ⊥
    · exact ih h
    · exact ⟨_, Subgroup.derivedSeries_normal G n, h, hn⟩

/-- A solvable direct factor contributes an abelian normal subgroup, even
for products with nonisomorphic factors. -/
theorem factor_nonsolvable {I : Type*} (G : I → Type*) [∀ i, Group (G i)]
    (h : ∀ H : Subgroup (∀ i, G i), H.Normal → IsMulCommutative H → H = ⊥)
    (i : I) [Nontrivial (G i)] : ¬ Group.IsSolvable (G i) := by
  intro hs
  obtain ⟨H, hH, hne, hc⟩ := last_derived hs
  let f := MonoidHom.mulSingle G i
  have hf : Injective f := by
    intro x y he
    change Pi.mulSingle (M := G) i x = Pi.mulSingle (M := G) i y at he
    simpa using congrFun he i
  have hn : (H.map f).Normal := by
    constructor
    rintro _ ⟨x, hx, rfl⟩ g
    refine ⟨g i * x * (g i)⁻¹, hH.conj_mem _ hx _, ?_⟩
    funext j
    change Pi.mulSingle (M := G) i (g i * x * (g i)⁻¹) j = (g * Pi.mulSingle (M := G) i x * g⁻¹) j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Pi.mulSingle_eq_of_ne hj]
  have hab : IsMulCommutative (H.map f) := by
    rw [← Subgroup.commutator_self_eq_bot_iff, ← Subgroup.map_commutator,
      hc, Subgroup.map_bot]
  exact hne ((Subgroup.map_eq_bot_iff_of_injective H hf).mp (h _ hn hab))

/-- For an order-five automorphism of a genus-zero curve, the eigenvalues
on vector fields are 1, z and 1/z. Their sum cannot be rational. -/
theorem trace_fifth_not_rational {F : Type*} [Field F] [CharZero F] {z : F}
    (hz : z ^ 5 = 1) (hne : z ≠ 1) (q : ℚ) :
    (q : F) ≠ 1 + z + z⁻¹ := by
  intro hq
  have hz₀ : z ≠ 0 := by rintro rfl; simp at hz
  have hs : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
    apply (mul_eq_zero.mp (show (z ^ 4 + z ^ 3 + z ^ 2 + z + 1) * (z - 1) = 0 by
      linear_combination hz)).resolve_right
    exact sub_ne_zero.mpr hne
  have he : (2 * q - 1) ^ 2 = 5 := by
    apply (Rat.cast_injective (α := F))
    push_cast
    rw [hq]
    field_simp
    linear_combination 4 * hs
  have hh : IsSquare ((5 : ℕ) : ℚ) :=
    ⟨2 * q - 1, by rw [← pow_two, he]; norm_num⟩
  exact (by norm_num : ¬IsSquare (5 : ℕ)) (Rat.isSquare_natCast_iff.mp hh)

end BeyondBox.FieldProducts
