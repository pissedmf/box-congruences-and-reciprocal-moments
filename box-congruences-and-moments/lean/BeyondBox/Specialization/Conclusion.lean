module

public import BeyondBox.Specialization.Avoidance

/-!
# Specialization and the measured-grid comparison

The arithmetic inputs are listed separately from the normalized
geometric estimate. This isolates their quantifier order. In particular
the permissible test degrees never enlarge the primitive element format.
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.Specialization.Chart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D K : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Fintype (K i)]
  {p : ℕ} [Fact p.Prime]

/-- Classical inputs for the fixed format of a chart. The closed
system, its projections and their heights depend on the grid but do
not refer to the test degree or to a particular prime. -/
structure Arithmetic (G : Chart K) (D : ι → Type*) [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] where
  n : ℕ
  pos : 0 < n
  e : ℕ
  lower : ℕ
  cover : ∀ (_ : ∀ i, Widths (D i)) (E : Finset (Digits D)), G.Projection D E
  height : ∀ s E, E ⊆ productGrid s → lower < (productGrid s).card →
    (cover s E).Heights (productGrid s).card n e
  open_bounds : ∀ k, ∃ b t m : ℕ, 0 < b ∧
    ∀ (p : ℕ) [Fact p.Prime] (s : ∀ i, Widths (D i))
    (a : Maps D K p) (E : Finset (Digits D)), E ⊆ productGrid s →
    m < (productGrid s).card → ∀ J : G.Selection s a E k,
      (cover s E).Certificate J (productGrid s).card b ∧
      (cover s E).Images J t ∧
      (cover s E).ValuesBounded J (productGrid s).card t

variable {G : Chart K}

omit [∀ i, Fintype (K i)] in
theorem lift_of_arithmetic (H : G.Arithmetic D) : G.Lift D H.n H.e := by
  intro k
  obtain ⟨b,t,m,hb,h⟩ := H.open_bounds k
  let bound := H.lower + m + H.e + t * (1 + Fintype.card ι)
  refine ⟨bound,b,Nat.cast_pos.mpr hb,?_⟩
  intro p hp s hM hP a E hs hE
  rw [volumeOf,Nat.cast_lt] at hM
  rw [Real.rpow_natCast,volumeOf,← Nat.cast_pow, Nat.cast_lt] at hP
  unfold bound at hM
  obtain ⟨x,J,hx,hJ⟩ := selected hE
  obtain ⟨hc,hi,hv⟩ := h p s a E hs (by omega) J
  exact Projection.realize hP hs (by omega) hc hi (H.height s E hs (by omega)) hv x hx hJ

theorem measured_grid (H : G.Arithmetic D) {Λ : Finset (ι → ℕ)} {d : ℕ} {ε : ℝ}
    (hd : Degree Λ d) (hm : Decreasing G.family)
    (hg : PrimeInput D G.family Λ d) (he : 0 < ε) :
    ∃ (k : ℕ) (A : ℝ), 0 ≤ A ∧ GridEstimate D G.family Λ ε k A (fun _ _ => True) :=
  comparison hd hm hg H.pos (lift_of_arithmetic H) he

theorem scalar {Λ : Finset (ι → ℕ)} {d : ℕ} {ε : ℝ}
    {U : Chart (Singles ι)} (H : U.Arithmetic D) (hU : U.family = scalarFamily Λ)
    (hd : Degree Λ d) (hg : PrimeInput D (scalarFamily Λ) Λ d)
    (he : 0 < ε) {C : ι → ℝ} (hc : ∀ i, 0 ≤ C i) :
    ∃ (k : ℕ) (A : ℝ), ∀ (p : ℕ) [Fact p.Prime] (S : ι → Finset ℤ),
      Enclosure D (singleSets p S) C → (∀ i, (S i).Nonempty) →
      (∀ i, Set.InjOn (fun x : ℤ => (x : ZMod p)) (S i)) →
      Comparison p S Λ k (A * (BoxMoments.box S).card ^ ε) := by
  have h := measured_grid H hd (hU.symm ▸ scalar_mono) (hU.symm ▸ hg) he
  rw [hU] at h
  obtain ⟨k,A,hA,h₁⟩ := h
  exact ⟨k,A * overhead D C ε,fun _ _ _ h hn hi =>
    Sparse.comparison hA he.le hc h₁ h hn hi⟩

end BeyondBox.Specialization.Chart
