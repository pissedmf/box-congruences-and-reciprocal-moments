module

public import BeyondBox.BaseCase.Empty

/-!
# The normalized prime estimate, Proposition 3 of Sparse Varieties

This implication uses fixed-pair truncation and the specified model
realizations. Arbitrary measured polynomial systems and the scalar and
mixed families all use the same implication.
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments BeyondBox.Sparse BeyondBox.Height
open scoped Classical

namespace BeyondBox.BaseCase

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (W j)]
  {Λ : Finset (J → ℕ)} {θ : J → ℝ} {F : Family W} {K N d r : ℕ} {α δ σ C : ℝ}
  {p : ℕ} [Fact p.Prime]

namespace Layout

variable (L : Layout ι W Λ)

open Asymptotic Geometry Support

variable {X : Inputs D W} {pairs : Datum → Prop} {E : Sites (Σ j, D j)}

def Realizations (pairs : Datum → Prop) (D : J → Type*) [∀ j, Fintype (D j)]
    [∀ j, DecidableEq (D j)] (d : ℕ) : Prop :=
  ∀ m : ℕ, 1 < m → ∀ u : J → Fin (m+1), Strict Λ m (net d m u) →
    ∀ σ : ℝ, 0 < σ → ∀ K N : ℕ, 3 < K → 2 ≤ N →
    Height.weight ι (Cluster.rate K) < σ/4 →
    L.Models pairs D (net d m u) K N (Cluster.rate K) σ

theorem choose_length (ι : Type*) [Fintype ι] (hs : 0 < σ) :
    ∃ K : ℕ, 3 < K ∧ Height.weight ι (Cluster.rate K) < σ/4 := by
  have hp := show 0 < σ/4 by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (max 3 (Fintype.card ι * 3 / (σ/4)))
  obtain ⟨hk',h⟩ := max_lt_iff.mp hk
  have hu : 3 < k := by exact_mod_cast hk'
  refine ⟨k,hu,?_⟩
  rw [Height.weight,Cluster.rate,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  exact (by rw [mul_comm (σ/4)]; exact (div_lt_iff₀ hp).mp h)

theorem normalized (h : L.Presents F) (hv : Truncated pairs) (hd : 0 < d)
    (hm : L.Realizations pairs D d) : PrimeInput D F Λ d := by
  intro α ha m hl u hs
  rcases Nat.eq_zero_or_pos (Fintype.card (Σ j, D j)) with hz|hn
  · exact ⟨1,no_digits hz ha⟩
  cases isEmpty_or_nonempty ι with
  | inl h₀ => exact ⟨1,L.no_rows ha⟩
  | inr h₀ =>
    have hp : 0 < separation D α := by unfold separation; positivity
    obtain ⟨k,hk,hk'⟩ := choose_length ι hp
    have hk₀ : 0 < k := by omega
    let ρ := (1/(4*m):ℚ)
    have hρ : 0 < ρ := by unfold ρ; positivity
    obtain ⟨n,⟨P⟩⟩ := Cluster.precision hk₀ (show 0 < (ρ:ℝ) by exact_mod_cast hρ) L.degree
    have hG := hm m hl u hs _ hp k n hk P.large hk'
    have h₁ := hk'.trans (by linarith : separation D α/4 < separation D α)
    exact ⟨k,L.uniform h hv ⟨L.window,L.degree,hk₀,hρ,P,
      fun j => (net_positive hd hl u j).le,L.strict hs hl,le_rfl⟩ ha hn h₁ hG⟩

end Layout

end BeyondBox.BaseCase
