module

public import BeyondBox.FieldProducts.Independent
public import BeyondBox.FieldProducts.Many

/-!
# Icosahedral extensions over quadratic fields
-/

@[expose] public section

noncomputable section

open Finset Function Filter Real
open scoped Classical

namespace BeyondBox.FieldProducts

abbrev A5 := alternatingGroup (Fin 5)

variable {Γ B : Type*} [Group Γ] [CommGroup B] {good : ℕ → Prop}

/-- Input from the individual realizations, elementary quadratic field theory
and the cyclicity of finite tame inertia images. Each choice of sign gives
such data. A prime denotes the chosen place over it. -/
structure InertiaData (Γ B : Type*) [Group Γ] [CommGroup B] (good : ℕ → Prop) where
  ρ : ℕ → Γ →* A5
  χ : ℕ → Γ →* B
  I : ℕ → Subgroup Γ
  realPlace : Subgroup Γ
  sq : ∀ n, good n → Squarefree n
  odd : ∀ n, good n → ¬2 ∣ n
  onto : ∀ n, 2 ≤ n → good n → Surjective (ρ n)
  real : ∀ n, 2 ≤ n → good n → realPlace ≤ (ρ n).ker
  support : ∀ n, 2 ≤ n → good n → ∀ p : ℕ, p.Prime →
    (p ∣ n ↔ ¬ I p ≤ (ρ n).ker)
  two : ∀ n, 2 ≤ n → good n → ∀ p : ℕ, p.Prime → ∀ γ ∈ I p, ρ n γ ^ 2 = 1
  quadratic : ∀ N, 2 ≤ N → Squarefree N → ∀ γ, χ N γ ^ 2 = 1
  ramified : ∀ N, 2 ≤ N → Squarefree N → ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ N →
    ∃ γ ∈ I p, χ N γ ≠ 1
  tame : ∀ n, 2 ≤ n → good n → ∀ N, 2 ≤ N → Squarefree N →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → IsCyclic ((I p).map ((χ N).prod (ρ n)))

namespace InertiaData

variable (d : InertiaData Γ B good)

/-- Different roots give different kernels, as witnessed by inertia. -/
theorem ker_distinct {m n : ℕ} (hm : 2 ≤ m) (hm' : good m)
    (hn : 2 ≤ n) (hn' : good n) (hne : m ≠ n) : (d.ρ m).ker ≠ (d.ρ n).ker := by
  intro hk
  have hp : m.primeFactors = n.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, (d.sq m hm').ne_zero, (d.sq n hn').ne_zero,
      ne_eq, not_false_eq_true, and_true]
    exact and_congr_right fun h ↦ by
      rw [d.support m hm hm' p h, d.support n hn hn' p h, hk]
  exact hne (by
    calc
      m = supportRad m := (Nat.prod_primeFactors_of_squarefree (d.sq m hm')).symm
      _ = supportRad n := by unfold supportRad; rw [hp]
      _ = n := Nat.prod_primeFactors_of_squarefree (d.sq n hn'))

/-- Total reality and all finite places, including the prime two. -/
theorem unramified {N n : ℕ} (hN : 2 ≤ N) (hN' : Squarefree N)
    (hn : 2 ≤ n) (hn' : good n) (hdiv : n ∣ N) :
    d.realPlace ⊓ (d.χ N).ker ≤ (d.ρ n).ker ∧
    ∀ p : ℕ, p.Prime → d.I p ⊓ (d.χ N).ker ≤ (d.ρ n).ker := by
  refine ⟨inf_le_left.trans (d.real n hn hn'), fun p hp ↦ ?_⟩
  by_cases hd : p ∣ n
  · have h₂ : p ≠ 2 := fun e ↦ d.odd n hn' (e ▸ hd)
    exact tame_pair _ _ _ (d.tame n hn hn' N hN hN' p hp h₂ hd)
      (fun γ _ ↦ d.quadratic N hN hN' γ) (d.two n hn hn' p hp)
      (d.ramified N hN hN' p hp h₂ (hd.trans hdiv))
  · exact inf_le_left.trans (not_not.mp (mt (d.support n hn hn' p hp).mpr hd))

/-- An explicit composite over the quadratic character with independent
coordinates and trivial relative inertia in each coordinate. -/
def Supports (h : ℝ) (N : ℕ) : Prop :=
  ∃ u : Finset ℕ, h ≤ (u.card : ℝ) ∧
    (∀ n ∈ u, good n ∧ n ∣ N) ∧
    (∀ a : u → A5, ∃ γ : Γ, d.χ N γ = 1 ∧ ∀ i : u, d.ρ i γ = a i) ∧
    (∀ n ∈ u, d.realPlace ⊓ (d.χ N).ker ≤ (d.ρ n).ker ∧
      ∀ p : ℕ, p.Prime → d.I p ⊓ (d.χ N).ker ≤ (d.ρ n).ker)

theorem supports_of_mem {h X : ℝ} {N : ℕ} (hmem : N ∈ radicands good h X) :
    d.Supports h N := by
  obtain ⟨hi, hs, u, hu, h⟩ := mem_filter.mp hmem
  refine ⟨u, hu, fun n hn ↦ (h n hn).2, ?_, ?_⟩
  · intro a
    exact independent_A5 (fun i : u ↦ d.ρ i)
      (fun i ↦ d.onto i (h i i.property).1 (h i i.property).2.1)
      (fun i j hij ↦ d.ker_distinct (h i i.property).1 (h i i.property).2.1
        (h j j.property).1 (h j j.property).2.1 (fun e ↦ hij (Subtype.ext e)))
      (d.χ N) a
  · intro n hn
    exact d.unramified (mem_Icc.mp hi).1 hs (h n hn).1 (h n hn).2.1 (h n hn).2.2

end InertiaData

/-- Elementary arithmetic of quadratic fields of one chosen sign. -/
structure Quadratics (K : Type*) where
  field : ℕ → K
  sign : K → Prop
  disc : K → ℝ
  injective : ∀ m n, 2 ≤ m → 2 ≤ n → Squarefree m → Squarefree n →
    field m = field n → m = n
  bound : ∀ N, 2 ≤ N → Squarefree N → sign (field N) ∧ disc (field N) ≤ 4 * (N : ℝ)

namespace Quadratics

variable {K : Type*} (q : Quadratics K) (d : InertiaData Γ B good)

/-- Many distinct quadratic fields of the chosen sign and discriminant
size, each with the stipulated quotient and inertia properties. -/
def Witnesses (h X Y : ℝ) : Prop :=
  ∃ s : Finset K, Y ≤ (s.card : ℝ) ∧ ∀ k ∈ s, q.sign k ∧ q.disc k ≤ X ∧
    ∃ N, q.field N = k ∧ 2 ≤ N ∧ Squarefree N ∧ d.Supports h N

theorem witnesses {h X Y : ℝ} (hl : Y ≤ ((radicands good h X).card : ℝ)) :
    q.Witnesses d h X Y := by
  let s := (radicands good h X).image q.field
  have hsize : (radicands good h X).card ≤ s.card := by
    refine card_le_card_of_injOn q.field (fun x hx ↦ mem_image_of_mem _ hx) ?_
    intro m hm n hn he
    obtain ⟨hi, hs, _⟩ := mem_filter.mp hm
    obtain ⟨hj, ht, _⟩ := mem_filter.mp hn
    exact q.injective _ _ (mem_Icc.mp hi).1 (mem_Icc.mp hj).1 hs ht he
  refine ⟨s, hl.trans (by exact_mod_cast hsize), ?_⟩
  intro k hk
  obtain ⟨N, hN, rfl⟩ := mem_image.mp hk
  have hu := d.supports_of_mem hN
  obtain ⟨hi, hs, _⟩ := mem_filter.mp hN
  obtain ⟨hn, hb⟩ := mem_Icc.mp hi
  have hl' : (N : ℝ) ≤ X / 4 := (Nat.le_floor_iff' (by omega)).mp hb
  obtain ⟨sign, disc⟩ := q.bound N hn hs
  exact ⟨sign, by linarith, N, rfl, hn, hs, hu⟩

theorem combined (supply : ∀ ε : ℝ, 0 < ε → ε < 55 / 94 → Supply good (55 / 94 - ε))
    {c r : ℝ} (hc : 0 < c) (hcb : c < 55 / 94) (hr : r < 55 / 94 - c) :
    ∀ᶠ X : ℝ in atTop, q.Witnesses d (c * log X / log (log X)) X (X ^ r) :=
  (many_growing_of_losses good d.sq hc hcb supply hr).mono fun _ hX ↦ q.witnesses d hX

end Quadratics

end BeyondBox.FieldProducts
