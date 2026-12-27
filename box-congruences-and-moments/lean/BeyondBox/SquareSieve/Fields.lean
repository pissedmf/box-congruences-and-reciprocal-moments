module

public import BeyondBox.SquareSieve.Groups
public import Mathlib.Tactic.Choose
public import Mathlib.Topology.Defs.Basic

/-!
# Tame discriminants and the two quadratic signs
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Function

/-- Arithmetic input on the ambient Galois group. The height is the
absolute discriminant of the field corresponding to a subgroup. -/
structure Places (Γ : Type*) [Group Γ] where
  infinity : Subgroup Γ
  inertia : ℕ → Subgroup Γ
  disc : Subgroup Γ → ℕ

variable {Γ : Type*} [Group Γ]

variable [TopologicalSpace Γ]

structure Profile (d : Places Γ) (n : ℕ) (ρ : Γ →* A5) : Prop where
  onto : Surjective ρ
  opened : IsOpen (ρ.ker : Set Γ)
  real : d.infinity ≤ ρ.ker
  off : ∀ p : ℕ, p.Prime → ¬ p ∣ n → d.inertia p ≤ ρ.ker
  ramified : ∀ p : ℕ, p.Prime → p ∣ n → 5 < p ∧
    ∃ σ : A5, orderOf σ = 2 ∧ (d.inertia p).map ρ = Subgroup.zpowers σ

/-- Standard tame discriminant formula for an arbitrary finite ramification
set and arbitrary inertia generators in the regular and quintic actions. -/
def TameFormula (d : Places Γ) : Prop :=
  ∀ ρ : Γ →* A5, Surjective ρ → IsOpen (ρ.ker : Set Γ) → ∀ (T : Finset ℕ) (g : ℕ → A5),
    (∀ p ∈ T, p.Prime ∧ p.Coprime (orderOf (g p)) ∧
      (d.inertia p).map ρ = Subgroup.zpowers (g p)) →
    (∀ p : ℕ, p.Prime → p ∉ T → d.inertia p ≤ ρ.ker) →
    d.disc ρ.ker = (∏ p ∈ T, p ^ regularIndex (g p)) ∧
    d.disc (quintic ρ) = ∏ p ∈ T, p ^ quinticIndex (g p)

variable {d : Places Γ} {n : ℕ} {ρ : Γ →* A5}

theorem Profile.discriminants (h : Profile d n ρ) (hs : Squarefree n) (ht : TameFormula d) :
    d.disc ρ.ker = n ^ 30 ∧ d.disc (quintic ρ) = n ^ 2 := by
  have hchoice (p : ℕ) : ∃ σ : A5, p ∈ n.primeFactors →
      orderOf σ = 2 ∧ (d.inertia p).map ρ = Subgroup.zpowers σ := by
    by_cases hp : p ∈ n.primeFactors
    · obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
      obtain ⟨σ,hσ⟩ := (h.ramified p hp' hd).2
      exact ⟨σ,fun _ => hσ⟩
    · exact ⟨1,fun h' => (hp h').elim⟩
  choose g hg using hchoice
  obtain ⟨he,hl⟩ := ht ρ h.onto h.opened n.primeFactors g (by
    intro p hp
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
    have h5 := (h.ramified p hp' hd).1
    exact ⟨hp', by rw [(hg p hp).1]; exact (Nat.coprime_primes hp' Nat.prime_two).mpr (by omega),
      (hg p hp).2⟩) (by
      intro p hp hp'
      exact h.off p hp fun hd => hp' (Nat.mem_primeFactors.mpr ⟨hp,hd,hs.ne_zero⟩))
  rw [he, hl]
  exact tame_powers hs g fun p hp => (hg p hp).1

theorem Profile.inertia_card (h : Profile d n ρ) {p : ℕ} (hp : p.Prime) (hd : p ∣ n) :
    Nat.card ((d.inertia p).map ρ) = 2 := by
  obtain ⟨σ, hσ, he⟩ := (h.ramified p hp hd).2
  rw [he, Nat.card_zpowers, hσ]

/-- Standard quadratic field theory in the odd fundamental discriminant case. -/
def QuadraticTheory (d : Places Γ) : Prop :=
  ∀ r : ℤ, Squarefree r → 1 < r.natAbs → r ≡ 1 [ZMOD 4] →
    ∃ χ : Γ →* C2, Surjective χ ∧ IsOpen (χ.ker : Set Γ) ∧ d.disc χ.ker = r.natAbs ∧
      (d.infinity ≤ χ.ker ↔ 0 < r) ∧
      ∀ p : ℕ, p.Prime → p ∣ r.natAbs → ∃ x ∈ d.inertia p, χ x ≠ 1

/-- Cyclicity of tame inertia in the compositum. Here every p > 5
is prime to the order of the full product group. -/
def TamePair (d : Places Γ) : Prop :=
  ∀ (ρ : Γ →* A5) (χ : Γ →* C2) (p : ℕ),
    IsOpen (ρ.ker : Set Γ) → IsOpen (χ.ker : Set Γ) → p.Prime → 5 < p →
    IsCyclic ((d.inertia p).map (χ.prod ρ))

def signed (a n : ℕ) : ℤ := if a = 1 then (n : ℤ) else -(n : ℤ)

theorem signed_properties {a : ℕ} (ha : a = 1 ∨ a = 3) (hn : 1 < n) (hc : n % 4 = a)
    (hs : Squarefree n) : Squarefree (signed a n) ∧ (signed a n).natAbs = n ∧
    signed a n ≡ 1 [ZMOD 4] ∧ (0 < signed a n ↔ a = 1) := by
  have he : (signed a n).natAbs = n := by unfold signed; split <;> simp
  refine ⟨Int.squarefree_natAbs.mp (by rwa [he]),he,?_,?_⟩
  · rcases ha with rfl | rfl <;> norm_num [signed, Int.ModEq] <;> omega
  · unfold signed
    split <;> omega

end BeyondBox.SquareSieve
