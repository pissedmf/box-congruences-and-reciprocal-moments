module

public import BeyondBox.Contact.Detect

/-!
# Selecting a fast threshold block

Adapted from the weighted averaging argument in BoxMoments.Cluster.Growth.
Here the thresholds are prescribed by the digit filtration.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Clustered BoxMoments.Dimension BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Contact

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N : ℕ} {S : Site k F α Λ K N} {p : Fin S.s}
  {L : Type} [Field L] {D : Scale L} {f : k →+* L} {y : Variables S.n → L}
  {θ u : ι → ℝ} {v : ℝ} {x : Variables S.n → k}

open Cluster

theorem factor {ρ : ℝ} (B : Measured S ρ) (hr : 0 < ρ)
    (hd : 0 < degree Λ) (e : Λ) (he : weight e.val u = 1) :
    ∃ i, eta Λ ρ + R ρ * B.θ i < u i ∧ ∀ j, B.θ j = B.θ i → u j ≤ u i := by
  suffices ∃ j, eta Λ ρ + R ρ * B.θ j < u j by
    obtain ⟨j,hj⟩ := this
    let s := univ.filter fun i => B.θ i = B.θ j
    have hj' : j ∈ s := by simp [s]
    obtain ⟨i,hi,hm⟩ := exists_max_image s u ⟨j,hj'⟩
    have h := (mem_filter.mp hi).2
    refine ⟨i,by rw [h];exact hj.trans_le (hm j hj'),fun l hl => ?_⟩
    exact hm l (mem_filter.mpr ⟨mem_univ _,hl.trans h⟩)
  by_contra! hh
  have hb : weight e.val u ≤
      (∑ j, (e.val j : ℝ))*eta Λ ρ + R ρ * weight e.val B.θ := by
    unfold weight
    rw [sum_mul,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply (mul_le_mul_of_nonneg_left (hh i) (Nat.cast_nonneg _)).trans
    exact le_of_eq (by ring)
  have hdeg : (∑ j, (e.val j : ℝ)) ≤ degree Λ := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (le_sup e.property)
  have heta : 0 < eta Λ ρ := by unfold eta; positivity
  have hc := mul_le_mul_of_nonneg_right hdeg heta.le
  have heq : (degree Λ : ℝ) * eta Λ ρ = 3*ρ/4 := by
    unfold eta
    field_simp
  have hf : R ρ * weight e.val B.θ < R ρ * (1-ρ) :=
    mul_lt_mul_of_pos_left (B.budget e) (by unfold R; positivity)
  rw [heq] at hc
  unfold R at hb hf
  nlinarith

theorem slice (G : Directions D S y u) (i : ι) (hi : 0 < u i)
    (hm : ∀ j, θ j = θ i → u j ≤ u i) :
    (∀ j, D.high (keep θ (θ i) y j) (-u i)) ∧
      ∃ j, D.Exact (keep θ (θ i) y j) (-u i) := by
  constructor
  · rintro ⟨j,l⟩
    by_cases h : θ j = θ i
    · simpa [keep,h] using D.lower (G.bound j l) (neg_le_neg (hm j h))
    simpa [keep,h] using D.zero (-u i)
  obtain ⟨j,hj⟩ := G.attain i hi
  exact ⟨⟨i,j⟩,by simpa [keep] using hj⟩

end BeyondBox.Contact
