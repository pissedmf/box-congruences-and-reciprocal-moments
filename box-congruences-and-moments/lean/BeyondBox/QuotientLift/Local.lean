module

public import BeyondBox.QuotientLift.RootTests
public import BeyondBox.WeightedDiagonal.Values

/-!
# The sieve selects ordinary and simple unexceptional contacts
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open NumberField IsDedekindDomain WeightedDiagonal Polynomial

lemma fixed_square {p : Qbar[X]} {s : ΓQ} (h : ¬ Moves p s) : ¬ Moves p (s ^ 2) := by
  rintro ⟨z,hz,hn⟩
  have he : s z = z := by
    by_contra hh
    exact h ⟨z,hz,hh⟩
  exact hn (by rw [sq,AlgEquiv.mul_apply,he,he])

variable {G J I U : Type*} [Group G] [Group J] {q : ΓQ →* J}
variable {D : Coordinates G J I} {C : D.Chart q U} {L : Arithmetic D.π q}
variable {K : U → Type} [∀ u, Field (K u)] [∀ u, NumberField (K u)]
variable {k : ℕ} {B : ℝ → Finset (Point k)} {N : Point k → ℕ}

namespace Places

variable (T : Places C L K)

/-- The local classification is only needed off the branch divisor and
at simple unexceptional contacts. No restriction is placed on deeper or
singular contacts. The sieve records the actual ideal multiplicities. -/
structure LocalData (u : U) (a : Ideal (𝓞 (K u))) (p : Qbar[X])
    (S : SieveData B N) (x : Point k) : Prop where
  fixed : ∀ v ∈ T.bad u, multiplicity v.asIdeal a = T.ord u v
  place : ∀ v, v ∉ T.bad u → ∃ i : S.I,
    S.ord i x = multiplicity v.asIdeal a ∧
    (S.ord i x = 0 → ∀ s ∈ T.inertia u v, ¬ Moves p s.val) ∧
    (S.ord i x = 1 → i ∉ S.support (S.base x) →
      (∃ s ∈ T.inertia u v, Moves p s.val) ∧
      ∀ s ∈ T.inertia u v, ¬ Moves p (s.val ^ 2))
  test : ∀ j, ∀ n : ℕ, n = 3 ∨ n = 5 → ∀ i, C.index i = u →
    let s := (T.frob j n i).val
    (i = C.base j → Moves p s ∧ ¬ Moves p (s ^ n)) ∧
    (i ≠ C.base j → ¬ Moves p s)

variable {T} {u : U} {a : Ideal (𝓞 (K u))} {p : Qbar[X]} {S : SieveData B N}
variable {x : Point k}

theorem LocalData.rootTests (h : T.LocalData u a p S x) (ha : a ≠ 0) (hx : S.Clean x) :
    T.RootTests u a p := by
  have hh (v : HeightOneSpectrum (𝓞 (K u))) (hv : v ∉ T.bad u) :
      (¬ v.asIdeal ^ 2 ∣ a) ∧ (v.asIdeal ∣ a ↔ ∃ s ∈ T.inertia u v, Moves p s.val) ∧
      (∀ s ∈ T.inertia u v, ¬ Moves p (s.val ^ 2)) := by
    obtain ⟨i,he,h₀,h₁⟩ := h.place v hv
    have hb : S.ord i x ≤ 1 := le_of_not_gt (fun h' ↦ hx i (Or.inl h'))
    have hm := FiniteMultiplicity.of_prime_left v.prime ha
    rw [hm.pow_dvd_iff_le_multiplicity, ← valuation_pos ha v, ← he]
    refine ⟨by omega,?_⟩
    by_cases hzero : S.ord i x = 0
    · exact ⟨⟨fun hg ↦ by omega, fun ⟨s,hs,hm⟩ ↦ (h₀ hzero s hs hm).elim⟩,
        fun s hs ↦ fixed_square (h₀ hzero s hs)⟩
    have ho : S.ord i x = 1 := by omega
    have hs : i ∉ S.support (S.base x) := fun he ↦ hx i (Or.inr ⟨he,by omega⟩)
    have hl := h₁ ho hs
    exact ⟨⟨fun _ ↦ hl.1,fun _ ↦ by omega⟩,hl.2⟩
  exact ⟨h.fixed,fun v hv ↦ (hh v hv).1,fun v hv ↦ (hh v hv).2.1,
    fun v hv ↦ (hh v hv).2.2,h.test⟩

end Places
end BeyondBox.QuotientLift
