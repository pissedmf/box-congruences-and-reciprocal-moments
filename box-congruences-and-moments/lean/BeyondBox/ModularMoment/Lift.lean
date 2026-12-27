module

public import BeyondBox.ModularMoment.Rows

/-!
# The positive lift preserves all equations and polynomial path tests
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.ModularMoment.Lift

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t p : ℕ} [Fact p.Prime]
    {Λ : Finset (ι → ℕ)} (d : Fin t → ℕ) (J : Fin t ↪ Λ)
    (G : Fin t → MvPolynomial ι (ZMod p)) (hΛ : ∀ j, Grid.simplex ι (d j) ⊆ Λ)
    (hd : ∀ j, (G j).totalDegree ≤ d j)

include hΛ hd

theorem supported (i : Λ) : Grid.Supported Λ (row J G i) := by
  by_cases hi : i ∈ Set.range J
  · obtain ⟨j,rfl⟩ := hi
    rw [row_at]
    exact fun e he => hΛ j (Grid.simplex_supported (hd j) e he)
  rw [row_else J G hi]
  simp [Grid.Supported,Grid.array]

/-- This applies over the residue field and over polynomial rings over its closure. -/
theorem evaluation {R : Type*} [CommRing R] (φ : ZMod p →+* R) (u : ι → R) (i : Λ) :
    Systems.evaluate Λ (coefficients d J G) i u =
      MvPolynomial.eval₂Hom φ u (row J G i) := by
  rw [← Grid.value_array (supported d J G hΛ hd i),Grid.value,← sum_coe_sort Λ]
  simp only [Systems.evaluate,Systems.linear,LinearMap.coe_mk,AddHom.coe_mk,Systems.monomials]
  refine sum_congr rfl fun e _ => ?_
  rw [← cast d J G hd i e,map_intCast]

variable {x : ι → ℤ} {a : ℕ}

theorem solution
    (hx : ∀ j, MvPolynomial.eval (fun i => (x i : ZMod p)) (G j) = 0)
    (i : Λ) : (p:ℤ) ∣ Systems.evaluate Λ (coefficients d J G) i x := by
  have he : ((Systems.evaluate Λ (coefficients d J G) i x : ℤ) : ZMod p) =
      Systems.evaluate Λ (coefficients d J G) i (fun l => (x l : ZMod p)) := by
    simp [Systems.evaluate,Systems.linear,Systems.monomials]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,he,evaluation d J G hΛ hd (RingHom.id _)]
  by_cases hi : i ∈ Set.range J
  · obtain ⟨j,rfl⟩ := hi
    rw [row_at]
    exact hx j
  rw [row_else J G hi,map_zero]

theorem rigid (hr : Curves.Rigid (List.ofFn G) a (fun i => (x i : ZMod p))) :
    Systems.Rigid Λ p a (coefficients d J G) x := by
  intro q hq hqp f hu hx hf
  have he := (Nat.prime_dvd_prime_iff_eq hq.out (Fact.out : p.Prime)).mp hqp
  subst q
  refine hr f ⟨hu,?_,?_⟩
  · intro i
    rw [hx,map_intCast]
  intro P hP
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hP
  rw [← row_at J G j,← evaluation d J G hΛ hd]
  exact hf (J j)

/-- One of the universal witnesses remains a unit at this prime. -/
theorem unit (hr : Curves.Rigid (List.ofFn G) a (fun i => (x i : ZMod p))) :
    ∃ b ∈ Witness.tests Λ a,
      ¬p ∣ (Witness.specialize (coefficients d J G) x b).natAbs :=
  Witness.unit (rigid d J G hΛ hd hr) (dvd_refl p)

/-- Pigeonhole the universal tests, preserving a fixed proportion of the sites. -/
theorem retain {σ : Type*} (E : Finset σ) (hE : E.Nonempty) (y : σ → ι → ℤ)
    (hr : ∀ z ∈ E, Curves.Rigid (List.ofFn G) a (fun i => (y z i : ZMod p))) :
    ∃ b ∈ Witness.tests Λ a, ∃ T ⊆ E, E.card ≤ (Witness.tests Λ a).card * T.card ∧
      ∀ z ∈ T, ¬p ∣ (Witness.specialize (coefficients d J G) (y z) b).natAbs := by
  let U (b : Witness.Base Λ) :=
    E.filter fun z => ¬p ∣ (Witness.specialize (coefficients d J G) (y z) b).natAbs
  have hn : (Witness.tests Λ a).Nonempty := by
    obtain ⟨z,hz⟩ := hE
    obtain ⟨b,hb,_⟩ := unit d J G hΛ hd (hr z hz)
    exact ⟨b,hb⟩
  have hs : E ⊆ (Witness.tests Λ a).biUnion U := by
    intro z hz
    obtain ⟨b,hb,hu⟩ := unit d J G hΛ hd (hr z hz)
    exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨hz,hu⟩⟩
  obtain ⟨b,hb,hm⟩ := exists_max_image (Witness.tests Λ a) (fun b => (U b).card) hn
  refine ⟨b,hb,U b,filter_subset _ _,?_,fun z hz => (mem_filter.mp hz).2⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans
    ((sum_le_sum (fun i hi => hm i hi)).trans_eq (by rw [sum_const,smul_eq_mul])))

end BeyondBox.ModularMoment.Lift
