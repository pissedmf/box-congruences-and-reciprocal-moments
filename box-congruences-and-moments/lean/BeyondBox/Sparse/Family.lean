module

public import BeyondBox.Sparse.Bound

/-!
# Uniformity in the prime, coefficients and path cutoff

A system is recorded by its accepted points at each cutoff. Inclusion
goes from a larger cutoff to a smaller one. The same fixed system may be
tested on different translates, with different finite sets of inputs.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.Sparse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D K : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Fintype (K i)]
  {p : ℕ} [Fact p.Prime]

abbrev Family (K : ι → Type*) := (p : ℕ) → [Fact p.Prime] → (ℕ → Values K p → Prop) → Prop

def Decreasing (F : Family K) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R), F p R → ∀ k l : ℕ, k ≤ l → ∀ y, R l y → R k y

def Degree (Λ : Finset (ι → ℕ)) (d : ℕ) : Prop :=
  0 < d ∧ (∀ e ∈ Λ, ∑ i, e i ≤ d) ∧ ∀ i, Pi.single i 1 ∈ Λ

def Strict (Λ : Finset (ι → ℕ)) (N : ℕ) (θ : ι → ℝ) : Prop :=
  ∀ e ∈ Λ, ∑ i, e i * θ i ≤ 1 - 1/(2*(N : ℝ))

/-- The geometric input, restricted to the rational net. -/
def PrimeInput (D : ι → Type*) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (F : Family K) (Λ : Finset (ι → ℕ)) (d : ℕ) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ N : ℕ, 1 < N → ∀ v : ι → Fin (N+1), Strict Λ N (net d N v) →
    ∃ (k : ℕ) (A : ℝ), 0 ≤ A ∧
      ∀ (p : ℕ) [Fact p.Prime] (a : Maps D K p) (R), F p R →
        Normalized a (net d N v) (R k) (A * (p : ℝ)^α)

variable {F : Family K} {Λ : Finset (ι → ℕ)} {d : ℕ}

omit [∀ i, Fintype (K i)] in
theorem fixed_mesh (hm : Decreasing F) (h : PrimeInput D F Λ d) {α : ℝ} (ha : 0 < α)
    {N : ℕ} (hn : 1 < N) :
    ∃ (k : ℕ) (A : ℝ), 0 ≤ A ∧
      ∀ (p : ℕ) [Fact p.Prime] (a : Maps D K p) (R), F p R →
        StrictTests a Λ d N (R k) (A * (p : ℝ)^α) := by
  let V := {v : ι → Fin (N+1) // Strict Λ N (net d N v)}
  choose k A hA hq using fun v : V => h α ha N hn v v.property
  refine ⟨univ.sup k, ∑ v, A v, sum_nonneg (fun v _ => hA v), ?_⟩
  intro p hp a R hR v hv g hw hd b E hs hr
  let w : V := ⟨v,hv⟩
  have hle : k w ≤ univ.sup k := le_sup (f := k) (mem_univ w)
  have he := hq w p a R hR g hw hd b E hs
    (fun x hx => hm _ _ hR _ _ hle _ (hr x hx))
  exact he.trans (mul_le_mul_of_nonneg_right
    (single_le_sum (f := A) (fun i _ => hA i) (mem_univ w)) (by positivity))

def GridEstimate (D : ι → Type*) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (F : Family K) (Λ : Finset (ι → ℕ)) (ε : ℝ) (k : ℕ) (A : ℝ)
    (limit : ℝ → ℕ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : ∀ i, Widths (D i)), limit (volumeOf s) p →
    ∀ (a : Maps D K p) (b : Values K p) (R), F p R → ∀ E : Finset (Digits D),
    E ⊆ productGrid s → (∀ x ∈ E, R k (observe a b x)) →
      ∀ θ, Admissible Λ θ → (E.card : ℝ) ≤ A * volumeOf s ^ ε * flatProduct s a θ

theorem bounded_range (hd : Degree Λ d) (hm : Decreasing F) (h : PrimeInput D F Λ d)
    {ε C : ℝ} (he : 0 < ε) (hc : 0 < C) :
    ∃ (k : ℕ) (B : ℝ), 0 ≤ B ∧ GridEstimate D F Λ ε k B (fun M p => (p : ℝ) ≤ M^C) := by
  obtain ⟨α,N,hα,hN,hmsh⟩ := mesh (measured K) hc he
  obtain ⟨k,A,hA,hq⟩ := fixed_mesh hm h hα hN
  refine ⟨k,front D A ε,front_nonneg _ hA he, ?_⟩
  intro p hp s hb a b R hR E hs hr θ ht
  exact moderate hd.1 hN hA he hα hmsh hb hd.2.1 hd.2.2 (hq p a R hR) ht b E hs hr

end BeyondBox.Sparse
