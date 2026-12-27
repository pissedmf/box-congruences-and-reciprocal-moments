module

public import BeyondBox.FieldProducts.ManyFields
public import BeyondBox.SquareSieve.Bounds

/-!
# The combined exponent 55/94 for independent extensions
-/

@[expose] public section

noncomputable section

open Finset Filter Real Function
open scoped Classical

namespace BeyondBox.FieldProducts


namespace LocalTheory

variable (v : LocalTheory) {w : SquareSieve.PrimePlaces} {a : ℕ}

/-- Compatibility of the chosen prolongations over the rational primes. -/
def Compatible (w : SquareSieve.PrimePlaces) : Prop :=
  ∀ p : ℕ, p.Prime → v.I p = w.data.inertia p

theorem eligible_of_parameter (hc : v.Compatible w) {n : ℕ}
    (h : SquareSieve.Parameter w a n) : v.Eligible n := by
  obtain ⟨_, hs, _, E, _, hg, hE, _, _, _, _, _, hi⟩ := h
  obtain ⟨hN, _, hr, _, ⟨e⟩⟩ := hE
  let f := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := Closure) E
  let ρ := e.toMonoidHom.comp f
  have hf : Surjective f := AlgEquiv.restrictNormalHom_surjective Closure
  have hρ : Surjective ρ := e.surjective.comp hf
  have hk : ρ.ker = f.ker := by
    ext σ
    change e (f σ) = 1 ↔ f σ = 1
    exact ⟨fun h ↦ e.injective (h.trans (map_one e).symm), fun h ↦ by rw [h, map_one]⟩
  have size (p : ℕ) (hp : p.Prime) :
      Nat.card ((v.I p).map ρ) = if p ∣ n then 2 else 1 := by
    rw [hc p hp, SquareSieve.card_of_same_ker hρ hf hk]
    exact (hi p hp).2
  have quiet (p : ℕ) (hp : p.Prime) (hd : ¬p ∣ n) : v.I p ≤ ρ.ker := by
    intro γ hγ
    let x : (v.I p).map ρ := ⟨ρ γ, γ, hγ, rfl⟩
    have hx : x ^ Nat.card ((v.I p).map ρ) = 1 := pow_card_eq_one'
    rw [size p hp, ite_eq_right hd, pow_one] at hx
    exact congrArg Subtype.val hx
  refine ⟨hs, fun hd ↦ (show ¬5 < (2 : ℕ) by decide) ((hi 2 Nat.prime_two).1 hd),
    ⟨⟨E, hN.to_finiteDimensional, hr, ρ, hρ, hk.trans E.restrictNormalHom_ker, ?_, ?_⟩⟩⟩
  · intro p hp
    refine ⟨fun hd hz ↦ ?_, fun hn ↦ Classical.byContradiction fun hd ↦ hn (quiet p hp hd)⟩
    have eq := size p hp
    rw [ite_eq_left hd, (Subgroup.map_eq_bot_iff _).mpr hz, Subgroup.card_bot] at eq
    contradiction
  · intro p hp γ hγ
    by_cases hd : p ∣ n
    · let x : (v.I p).map ρ := ⟨ρ γ, γ, hγ, rfl⟩
      have hx : x ^ Nat.card ((v.I p).map ρ) = 1 := pow_card_eq_one'
      rw [size p hp, ite_eq_left hd] at hx
      exact congrArg Subtype.val hx
    · rw [MonoidHom.mem_ker.mp (quiet p hp hd hγ), one_pow]

theorem supply_controlled (hc : v.Compatible w)
    (h : SquareSieve.Lower (SquareSieve.parametersUpTo w a) (55 / 94)) :
    ∀ ε : ℝ, 0 < ε → ε < 55 / 94 → Supply v.Eligible (55 / 94 - ε) := by
  intro ε he _
  obtain ⟨A, hA, hp⟩ := h ε he
  refine ⟨A, hA, ?_⟩
  filter_upwards [hp] with X hX
  have hsub : {n : ℕ | SquareSieve.Parameter w a n ∧ (n : ℝ) ≤ X} ⊆
      (rootsUpTo v.Eligible X : Set ℕ) := by
    rintro n ⟨hn, hn'⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn.1, Nat.le_floor hn'⟩, v.eligible_of_parameter hc hn⟩
  have hcount := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hcount
  exact hX.trans (Nat.cast_le.mpr hcount)

/-- The synthesis corollary, with the stronger supply from D05. -/
theorem independent_combined (hcw : v.Compatible w)
    (lower : SquareSieve.Lower (SquareSieve.parametersUpTo w a) (55 / 94))
    (positive : Bool) {c r : ℝ}
    (hc : 0 < c) (hcb : c < 55 / 94) (hr : r < 55 / 94 - c) :
    ∀ᶠ X : ℝ in atTop, X ^ r ≤ manyCount positive (c * log X / log (log X)) X :=
  v.combined positive (v.supply_controlled hcw lower) hc hcb hr

end LocalTheory

end BeyondBox.FieldProducts
