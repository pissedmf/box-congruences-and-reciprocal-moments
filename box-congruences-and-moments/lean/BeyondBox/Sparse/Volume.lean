module

public import BeyondBox.Sparse.Family

/-!
# From a prime loss to a volume loss for sparse systems

We make two calls to the prime bound. One cutoff is chosen for a
replacement prime of bounded size and the other for the remaining
interval of primes. Both are fixed before any system is specified.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.Sparse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D K : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Fintype (K i)]
  {p : ℕ} [Fact p.Prime]

/-- The arithmetic specialization problem, without any estimate on the
number of points or flat factors. Only the *upper* exponent C for the
new prime must be chosen before the path test k. -/
def Replacement (D : ι → Type*) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (F : Family K) (d : ℕ) (C : ℝ) : Prop :=
  ∀ k : ℕ, ∃ (m B : ℝ), 0 ≤ m ∧ 0 < B ∧
  ∀ (p : ℕ) [Fact p.Prime] (s : ∀ i, Widths (D i)),
    m < volumeOf s → volumeOf s ^ B < (p : ℝ) →
    ∀ (a : Maps D K p) (b : Values K p) (R), F p R → ∀ E : Finset (Digits D),
    E ⊆ productGrid s → (∀ x ∈ E, R k (observe a b x)) →
      ∃ (q : ℕ) (_ : Fact q.Prime),
        volumeOf s ≤ (q : ℝ) ^ (1/(2*(d : ℝ))) ∧ (q : ℝ) ≤ volumeOf s ^ C ∧
        ∃ (a' : Maps D K q) (b' : Values K q) (R' : ℕ → Values K q → Prop), F q R' ∧
          Reflects s a a' ∧ ∀ x ∈ E, R' k (observe a' b' x)

theorem raise_constant {s : ∀ i, Widths (D i)} {a : Maps D K p} {A B ε : ℝ} {θ : ι → ℝ}
    (h : A ≤ B) : A * volumeOf s ^ ε * flatProduct s a θ ≤
      B * volumeOf s ^ ε * flatProduct s a θ := by
  have hv := zero_lt_one.trans_le (volume_pos s)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
    (zero_le_one.trans (flat_one s a θ))

theorem volume {F : Family K} {Λ : Finset (ι → ℕ)} {d : ℕ} {ε C : ℝ}
    (hd : Degree Λ d) (hm : Decreasing F) (h : PrimeInput D F Λ d)
    (hc : 0 < C) (ht : Replacement D F d C) (he : 0 < ε) :
    ∃ (k : ℕ) (A : ℝ), 0 ≤ A ∧ GridEstimate D F Λ ε k A (fun _ _ => True) := by
  obtain ⟨k,X,hX,hx⟩ := bounded_range hd hm h he hc
  obtain ⟨m,B,hM,hB,hq⟩ := ht k
  obtain ⟨l,Y,hY,hy⟩ := bounded_range hd hm h he hB
  refine ⟨max k l, m + X + Y, by positivity, ?_⟩
  intro p hp s _ a b R hR E hs hr θ hθ
  have h0 := volume_pos s
  have h1 := Real.one_le_rpow h0 he.le
  by_cases hsm : volumeOf s ≤ m
  · refine le_trans ?_ (raise_constant (show m ≤ m + X + Y by linarith))
    exact (Nat.cast_le.mpr (card_le_card hs)).trans (hsm.trans
      ((le_mul_of_one_le_right hM h1).trans
        (le_mul_of_one_le_right (by positivity) (flat_one s a θ))))
  by_cases hbp : (p : ℝ) ≤ volumeOf s ^ B
  · exact (hy p s hbp a b R hR E hs
      (fun x hxe => hm _ R hR _ _ (le_max_right k l) _ (hr x hxe)) θ hθ).trans
        (raise_constant (by linarith))
  obtain ⟨q,hprime,hlo,hhi,a',b',R',hR',hrefl,hr'⟩ :=
    hq p s (lt_of_not_ge hsm) (lt_of_not_ge hbp) a b R hR E hs
      (fun x hxe => hm _ R hR _ _ (le_max_left k l) _ (hr x hxe))
  have hq' := hx q s hhi a' b' R' hR' E hs hr' _ (uniform_feasible hd.1 hd.2.1)
  exact hq'.trans ((mul_le_mul_of_nonneg_left (reflected s hrefl hlo θ)
    (by positivity)).trans (raise_constant (by linarith)))

end BeyondBox.Sparse
