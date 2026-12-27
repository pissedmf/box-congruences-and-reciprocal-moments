module

public import BeyondBox.MarkedComparison.Full

/-!
# Recovering every chosen subbox from a local cell classification
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {ι κ γ β τ : Type*} [Fintype ι]
  {S : Search κ} {Ω : Finset (κ → ℕ)}

namespace Atlas

variable (A : Atlas S Ω ι γ β τ)

/-- The selected interval label tells whether the changed coordinate lies in
the prescribed interval for the disclosed modulus. -/
def refines (iq : κ) (J : ℕ → κ → Finset ℕ) : Prop :=
  ∃ flag : τ → (κ → ℕ) → γ → Prop, ∀ u ∈ A.index, ∀ y ∈ (A.label u).rows Ω,
    ∀ c ∈ (A.cut u).cells y, ∀ m : ℕ, (A.cut u).lo y c < m → m ≤ (A.cut u).hi y c →
      (m * y (S.coord (A.tag u).1) ∈ J (y iq) (S.coord (A.tag u).1) ↔ flag u y c)

/-- The subbox can depend arbitrarily on the modulus. -/
theorem matched_subbox {x x' : κ → ℕ} (h : A.matched x x') {iq : κ}
    (fixed : ∀ u ∈ A.index, S.coord (A.tag u).1 ≠ iq)
    {J : ℕ → κ → Finset ℕ} (cut : A.refines iq J) :
    (∀ i, x i ∈ J (x iq) i) ↔ ∀ i, x' i ∈ J (x' iq) i := by
  obtain ⟨flag,hf⟩ := cut
  rcases h with rfl | ⟨u,hu,y,hy,c,hc,⟨p,hp,rfl⟩,⟨q,hq,rfl⟩⟩
  · rfl
  · have hp' := hf u hu y hy c hc _ (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2
    have hq' := hf u hu y hy c hc _ (mem_filter.mp hq).2.1 (mem_filter.mp hq).2.2
    refine forall_congr' fun i => ?_
    have hi := (fixed u hu).symm
    by_cases he : i = S.coord (A.tag u).1
    · simpa only [he,restore,ite_true,ite_eq_right hi] using hp'.trans hq'.symm
    · simp [restore,hi,he]

theorem support_subbox (hA : A.faithful) {x x' : κ → ℕ}
    (hx : x ∈ Ω) (hx' : x' ∈ Ω) {b : β} (h : 0 < A.K x b) (h' : 0 < A.K x' b)
    {iq : κ} (fixed : ∀ u ∈ A.index, S.coord (A.tag u).1 ≠ iq)
    {J : ℕ → κ → Finset ℕ} (cut : A.refines iq J) :
    (∀ i, x i ∈ J (x iq) i) ↔ ∀ i, x' i ∈ J (x' iq) i :=
  A.matched_subbox (A.match_success hA hx hx' h h') fixed cut

end Atlas

end BeyondBox.MarkedComparison
