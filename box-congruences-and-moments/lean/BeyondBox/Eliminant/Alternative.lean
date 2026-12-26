module

public import BeyondBox.Eliminant.Weight

/-!
# Polynomial parametrization or a nonzero high-weight relative invariant
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BeyondBox.Taylor
open scoped Classical

namespace BeyondBox.Eliminant

variable {F E : Type} [Field F] [Field E] {m J N : ℕ}

variable [CharZero E] [IsAlgClosed E]
variable (f : Fin 2 → E[X]) {v : E[X]}

def lowPair (m J : ℕ) : Prop :=
  ∃ (u : E[X]) (p : Fin 2 → E[X]), u.eval 0 = 0 ∧ ¬ Same J u 0 ∧
    (∀ i, Same J ((f i).comp u) (p i)) ∧ ∀ i, (p i).natDegree ≤ m

omit [IsAlgClosed E] in
theorem short (h : ¬ (system E m J).free (readPair J f)) : lowPair f m J := by
  unfold Family.free at h
  push Not at h
  obtain ⟨z,hz,he⟩ := h
  refine ⟨arc z,fun i => truncate m ((f i).comp (arc z)),arc_zero z,
    arc_nonzero hz,?_,fun _ => low _ _⟩
  intro i
  apply drop
  intro l hl
  have ha : high (readPair J f) (i,⟨l,hl⟩) z = 0 := he (i,⟨l,hl⟩)
  rwa [high_read] at ha

theorem alternative (hr : Family.Projection E)
    (hJ : 0 < J) (hp : 0 < N) (hN : ∀ j, 0 < j → j ≤ J → j ∣ N) :
    lowPair f m J ∨
    ∃ P : MvPolynomial (Params J) ℚ, P.totalDegree ≤ cost J m N ∧
      value P (readPair J f) ≠ 0 ∧
      ∀ v : E[X], v.eval 0 = 0 → (v.coeff 1 ≠ 0 ∨ v = 0) →
        value P (readPair J (compose f v)) =
        value P (readPair J f) * v.coeff 1 ^ weight J N := by
  by_cases h : (system E m J).free (readPair J f)
  · right
    have hd (k : Tags m J) : 0 < order k ∧ order k ∣ N ∧ N/order k ≤ N/(m+1) := by
      obtain ⟨ha,hb⟩ := mem_Ioc.mp k.2.property
      exact ⟨Nat.zero_lt_of_lt ha,hN _ (Nat.zero_lt_of_lt ha) hb,
        Nat.div_le_div_left ha (Nat.succ_pos _)⟩
    obtain ⟨a,P,hP,hx,he,hs⟩ := hr (system E m J) hJ hp hd _ h
    refine ⟨P,hP,hx,fun v => invariance (m := m) f _ hJ hp hN ?_ hs⟩
    intro u hu ha
    exact (he _).mpr (preserve f a ((he _).mp hx) hu ha)
  exact Or.inl (short f h)

end BeyondBox.Eliminant
