module

public import BeyondBox.SpecializationFields.Realization
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# Regular indices and the density corollaries
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.SpecializationFields

open EmbeddedField

variable {G : Type*} [Group G]

/-- The last nontrivial term of the derived series works without finiteness. -/
theorem last_derived (G : Type*) [Group G] [Nontrivial G] [h : Group.IsSolvable G] :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ IsMulCommutative A := by
  obtain ⟨n,hn⟩ := h
  induction n with
  | zero => exact (top_ne_bot ((Subgroup.derivedSeries_zero G).symm.trans hn)).elim
  | succ n ih =>
    by_cases hz : Subgroup.derivedSeries G n = ⊥
    · exact ih hz
    exact ⟨_,Subgroup.derivedSeries_normal G n,hz,
      Subgroup.commutator_self_eq_bot_iff.mp hn⟩

variable [Fintype G]

/-- The orbits of a regular permutation are the cosets of the cyclic subgroup. -/
def regularIndex (g : G) : ℝ :=
  (Fintype.card G : ℝ) - (Subgroup.zpowers g).index

theorem regularIndex_eq (g : G) :
    regularIndex g = Fintype.card G * (1 - 1/(orderOf g : ℝ)) := by
  have h := (Subgroup.zpowers g).index_mul_card
  rw [Nat.card_eq_fintype_card,Fintype.card_zpowers,Nat.card_eq_fintype_card] at h
  have ht : ((Subgroup.zpowers g).index : ℝ) * orderOf g = Fintype.card G := by
    exact_mod_cast h
  have ho : 0 < (orderOf g : ℝ) := Nat.cast_pos.mpr (orderOf_pos g)
  rw [regularIndex,mul_sub,mul_one,← mul_div_assoc,mul_one,← (eq_div_iff ho.ne').mpr ht]

theorem regular_threshold {g : G} (hg : g ≠ 1) :
    1 / (Fintype.card G : ℝ) < 1 / regularIndex g := by
  have ho : 1 < orderOf g := by
    have := orderOf_pos g
    have := mt orderOf_eq_one_iff.mp hg
    omega
  rw [regularIndex_eq]
  exact index_threshold (Nat.cast_pos.mpr Fintype.card_pos) (by exact_mod_cast ho)

def LeastIndex (A : Subgroup G) (g : G) : Prop :=
  g ∈ A ∧ g ≠ 1 ∧ ∀ h ∈ A, h ≠ 1 → regularIndex g ≤ regularIndex h

theorem least_exists {A : Subgroup G} (ha : A ≠ ⊥) : ∃ g, LeastIndex A g := by
  obtain ⟨x,hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp ha
  let s := {g : G | g ∈ A ∧ g ≠ 1}
  have hs : s.Nonempty := ⟨x.1,x.2,fun h => hx (Subtype.ext h)⟩
  obtain ⟨g,hg,hle⟩ := Set.exists_min_image s regularIndex (Set.toFinite _) hs
  exact ⟨g,hg.1,hg.2,fun h h₁ h₂ => hle h ⟨h₁,h₂⟩⟩

/-- The external lower half of the weak Malle prediction in the regular action. -/
def WeakMalle (G : Type*) [Group G] [Fintype G] : Prop :=
  ∀ g : G, LeastIndex ⊤ g → Lower (total G) (1 / regularIndex g)

/-- Alberts, Corollary 1.7, keeping its existence premise and log factor. -/
def Alberts (G : Type*) [Group G] [Fintype G] : Prop :=
  (∃ E, HasGroup G E) → ∀ A : Subgroup G, A.Normal → A ≠ ⊥ → IsMulCommutative A →
    ∀ g, LeastIndex A g →
      ∃ b : ℝ, 0 ≤ b ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ X : ℝ in atTop, c * X ^ (1 / regularIndex g) * (log X) ^ b ≤ total G X

namespace Realization

variable {τ κ : Type*} {f : τ → κ} {d : κ → ℕ} {B : ℕ} {N : Counted f d B}
    {L : Realization N} {a e c : ℝ}

theorem malle [Nontrivial G] (hm : WeakMalle G)
    (hs : Expansion (fun X => (L.specializations X).card) c a e)
    (hc : 0 < c) (he : e < a) (ha : a < 1 / (Fintype.card G : ℝ)) :
    ∃ δ, L.Negligible G δ := by
  obtain ⟨g,hg⟩ := least_exists (A := (⊤ : Subgroup G)) top_ne_bot
  exact ⟨_,negligible hs hc he (hm g hg) (ha.trans (regular_threshold hg.2.1))⟩

theorem abelian_normal (h : L.Regular G) (al : Alberts G)
    (A : Subgroup G) (hn : A.Normal) (hne : A ≠ ⊥) (hab : IsMulCommutative A)
    (hs : Expansion (fun X => (L.specializations X).card) c a e)
    (hc : 0 < c) (he : e < a) (ha : a < 1 / (Fintype.card G : ℝ)) :
    ∃ δ, L.Negligible G δ := by
  obtain ⟨g,hg⟩ := least_exists hne
  obtain ⟨b,hb,hl⟩ := al (h.exists_field hs hc he) A hn hne hab g hg
  exact ⟨_,negligible hs hc he (lower_of_log_factor hb hl) (ha.trans (regular_threshold hg.2.1))⟩

theorem solvable [Nontrivial G] [Group.IsSolvable G] (h : L.Regular G) (al : Alberts G)
    (hs : Expansion (fun X => (L.specializations X).card) c a e)
    (hc : 0 < c) (he : e < a) (ha : a < 1 / (Fintype.card G : ℝ)) :
    ∃ δ, L.Negligible G δ := by
  obtain ⟨A,hn,hne,hab⟩ := last_derived G
  exact abelian_normal h al A hn hne hab hs hc he ha

theorem symmetric {n Z : ℕ} (hn : 3 ≤ n) (localData : RegularIndices n Z)
    (bsw : Lower (fun Y => (squarefreeFields n Y).card) (1/2 + 1/((n : ℝ)-1)))
    (hs : Expansion (fun X => (L.specializations X).card) c a e)
    (hc : 0 < c) (he : e < a) (ha : a < 1 / (n.factorial : ℝ)) :
    L.Negligible (Sym n) ((1 + 2/((n : ℝ)-1)) / (n.factorial : ℝ) - a) := by
  apply negligible hs hc he (symmetric_total localData bsw)
  exact ha.trans (symmetric_threshold (Nat.cast_pos.mpr (Nat.factorial_pos n))
    (by exact_mod_cast (show 1 < n by omega)))

end Realization

end BeyondBox.SpecializationFields
