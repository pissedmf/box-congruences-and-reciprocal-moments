module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring

/-!
# Private branch lines and simultaneous transitivity for translated cubics
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

variable {k K : Type*} [Field k] [Field K]

/-- Two different translates with a common slope outside the base field have
parallel, distinct branch lines. -/
theorem private_parallel (ι : k →+* K) (hi : Function.Injective ι) (γ : K) (hγ : ∀ a, ι a ≠ γ)
    (b c d e : k) (h : (b,c) ≠ (d,e)) (D : K) :
    γ * (D + ι b) - ι c ≠ γ * (D + ι d) - ι e := by
  intro he
  have hx : γ * ι (b - d) = ι (c - e) := by
    rw [map_sub, map_sub]
    linear_combination he
  by_cases hb : b = d
  · subst d
    have hc : c = e := by
      apply hi
      exact sub_eq_zero.mp (by simpa using hx.symm)
    exact h (Prod.ext rfl hc)
  · apply hγ ((c - e) / (b - d))
    have hne : ι (b - d) ≠ 0 := by rw [← map_zero ι, hi.ne_iff]; exact sub_ne_zero.mpr hb
    rw [map_div₀, div_eq_iff hne]
    exact hx.symm

/-- A pair of different slopes costs at most one exceptional specialization. -/
theorem crossing (γ δ b c d e D : K) (h : γ ≠ δ)
    (he : γ * (D + b) - c = δ * (D + d) - e) :
    D = (δ * d - γ * b + c - e) / (γ - δ) := by
  rw [eq_div_iff (sub_ne_zero.mpr h)]
  linear_combination he

variable {G I : Type*} [Group G]

/-- On a three-element set a permutation with one fixed point is a transposition. -/
def PrivateInertia (ρ : I → G →* Equiv.Perm (Fin 3)) : Prop :=
  ∀ i, ∃ t : G, (∀ j, j ≠ i → ρ j t = 1) ∧ ∃ c, ∀ x, ρ i t x = x ↔ x = c

theorem private_move (ρ : I → G →* Equiv.Perm (Fin 3)) (inertia : PrivateInertia ρ)
    (trans : ∀ i a b, ∃ g, ρ i g a = b) (i : I) (a b : Fin 3) :
    ∃ t : G, (∀ j, j ≠ i → ρ j t = 1) ∧ ρ i t a = b := by
  by_cases hab : a = b
  · exact ⟨1, fun j _ => map_one _, by simp [hab]⟩
  obtain ⟨t,ht,c,hc⟩ := inertia i
  obtain ⟨d,hda,hdb⟩ : ∃ d : Fin 3, d ≠ a ∧ d ≠ b := by
    by_cases h : (0 : Fin 3) ≠ a ∧ (0 : Fin 3) ≠ b
    · exact ⟨0,h⟩
    by_cases h' : (1 : Fin 3) ≠ a ∧ (1 : Fin 3) ≠ b
    · exact ⟨1,h'⟩
    exact ⟨2, by omega⟩
  obtain ⟨g,hg⟩ := trans i c d
  let u := g * t * g⁻¹
  have hu (x : Fin 3) : ρ i u (ρ i g x) = ρ i g (ρ i t x) := by
    simp [u, Equiv.Perm.mul_apply]
  have hd : ρ i u d = d := by
    rw [← hg, hu, (hc _).mpr rfl]
  have h₁ : ρ i u a ≠ d := fun h => hda ((ρ i u).injective (h.trans hd.symm)).symm
  have h₂ : ρ i u a ≠ a := by
    obtain ⟨x,hx⟩ := (ρ i g).surjective a
    intro h
    rw [← hx, hu] at h
    have e := (hc x).mp ((ρ i g).injective h)
    exact hda (hg.symm.trans (by rwa [← e]))
  refine ⟨u, fun j hj => ?_, by omega⟩
  simp [u, ht j hj]

/-- Private transpositions and transitivity in each cubic imply transitivity on
all simultaneous choices. This also applies to every subset of the slots. -/
theorem simultaneous (ρ : I → G →* Equiv.Perm (Fin 3)) (inertia : PrivateInertia ρ)
    (trans : ∀ i a b, ∃ g, ρ i g a = b) (a b : I → Fin 3) (s : Finset I) :
    ∃ g, ∀ i ∈ s, ρ i g (a i) = b i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨t,ht,hit⟩ := private_move ρ inertia trans i (ρ i g (a i)) (b i)
    refine ⟨t * g, fun j hj => ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply]
    rcases mem_insert.mp hj with rfl|hj
    · exact hit
    · rw [ht j (fun he => hi (he ▸ hj)), hg j hj]
      rfl

end BeyondBox.CubicFourier
