module

public import BeyondBox.Sparse.Reflection

/-!
# Two exponents in the specialization argument

The upper bound on the *replacement* prime is independent of the test
degree. The threshold for requiring a replacement can depend on it.
Keeping these separate avoids a circular choice of a path cutoff.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.Sparse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D K : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Fintype (K i)]
  {p : ℕ} [Fact p.Prime]

theorem absorb_prime {M P C α δ : ℝ}
    (hm : 1 ≤ M) (hp : 1 ≤ P) (hb : P ≤ M^C) (ha : 0 ≤ α) (hd : C*α ≤ δ) :
    P^α ≤ M^δ := by
  have h := Real.rpow_le_rpow (zero_le_one.trans hp) hb ha
  rw [← Real.rpow_mul (zero_le_one.trans hm)] at h
  exact h.trans (Real.rpow_le_rpow_of_exponent_le hm hd)

theorem mesh (m : ℝ) {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) :
    ∃ (α : ℝ) (N : ℕ), 0 < α ∧ 1 < N ∧ C * (α + m * (2 / (N : ℝ))) ≤ ε/2 := by
  obtain ⟨N,hn⟩ := exists_nat_gt (max (1:ℝ) (8*C*m/ε))
  have hn' := (le_max_left _ _).trans_lt hn
  have hn'' := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hn)
  refine ⟨ε / (4 * C), N, by positivity, by exact_mod_cast hn', ?_⟩
  rw [mul_add, show C * (ε / (4*C)) = ε/4 by field_simp]
  have h : C * (m * (2 / (N : ℝ))) ≤ ε/4 := by
    field_simp
    nlinarith
  linarith

def front (D : ι → Type*) [∀ i, Fintype (D i)] (A ε : ℝ) :=
  A * factor D * logConstant (exponent D) (ε/2)

omit [DecidableEq ι] in
theorem front_nonneg (D : ι → Type*) [∀ i, Fintype (D i)] {A ε : ℝ} (hA : 0 ≤ A)
    (he : 0 < ε) : 0 ≤ front D A ε := by
  have := zero_le_one.trans (factor_one D)
  unfold front logConstant
  positivity

theorem moderate {a : Maps D K p} {Λ : Finset (ι → ℕ)} {d N : ℕ}
    {R : Values K p → Prop} {A ε α C : ℝ} {s : ∀ i, Widths (D i)}
    (hd : 0 < d) (hn : 1 < N) (hA : 0 ≤ A) (he : 0 < ε) (ha : 0 < α)
    (hmesh : C * (α + measured K * (2/N)) ≤ ε/2)
    (hp : (p : ℝ) ≤ volumeOf s ^ C)
    (hdg : ∀ e ∈ Λ, ∑ i, e i ≤ d) (hu : ∀ i, Pi.single i 1 ∈ Λ)
    (tests : StrictTests a Λ d N R (A * (p : ℝ)^α))
    {θ : ι → ℝ} (ht : Admissible Λ θ)
    (b : Values K p) (E : Finset (Digits D))
    (hs : E ⊆ productGrid s) (hr : ∀ x ∈ E, R (observe a b x)) :
    (E.card : ℝ) ≤ front D A ε * volumeOf s ^ ε * flatProduct s a θ := by
  have hm := volume_pos s
  have hP := prime_one p
  have h₁ := endpoint hd hn (by positivity) (half_pos he) hdg hu tests ht s b E hs hr
  have hn' : 0 ≤ measured K := by unfold measured; positivity
  have h₂ := absorb_prime hm hP.le hp (by positivity) hmesh
  have hx := front_nonneg D hA he
  have hf := zero_le_one.trans (flat_one s a θ)
  have hM := zero_lt_one.trans_le hm
  refine h₁.trans ?_
  calc
    _ = front D A ε * (volumeOf s ^ (ε/2) *
          (p : ℝ) ^ (α + measured K * (2 / N))) * flatProduct s a θ := by
        rw [Real.rpow_add (zero_lt_one.trans hP)]
        unfold front
        ring
    _ ≤ front D A ε * (volumeOf s ^ (ε/2) * volumeOf s ^ (ε/2)) * flatProduct s a θ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h₂ (by positivity)) hx) hf
    _ = _ := by rw [← Real.rpow_add hM, add_halves]

end BeyondBox.Sparse
