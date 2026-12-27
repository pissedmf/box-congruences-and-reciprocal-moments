module

public import BeyondBox.PlaneGlobal.Projection

/-!
# Recovering the local motion from a point on the normalized branch
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.PlaneDeformation BeyondBox.FibreFamily
open scoped Classical

namespace BeyondBox.PlaneGlobal

variable {k : Type} [Field k] {γ : Fin 2 → ℝ} {δ : ℝ} {d : ℕ}
  {T : Frozen k (Fin 2) γ δ}

namespace Weights

variable (W : Weights T) (c : T.C) (B : Model k (Slot (T.m c)) d W.q)

def root : Root B.D B.A B.r (T.m c) where
  den := W.den c
  step := 1/(W.q:ℝ)
  nonneg := by positivity
  value := B.normalized ▸ B.value
  ground := B.parameter
  slope := W.slope c
  positive := T.pos c

def block (j : Fin 2) := PowerSeries.trunc (2*T.m c+1) (move B.u j)

theorem block_at (j : Fin 2) (a : Fin (2*T.m c+1)) :
    (W.block c B j).coeff a.val = B.u (j,a) := by
  rw [block,PowerSeries.coeff_trunc,ite_eq_left a.isLt,move_at]

theorem block_degree (j : Fin 2) : (W.block c B j).natDegree ≤ 2*T.m c :=
  Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _)

def motion (j : Fin 2) : Motion (W.root c B) (γ j) where
  cap := W.cap j
  weight := W.value j
  table := W.block c B j
  bounded := W.block_degree c B j
  integral := by
    constructor
    · intro i
      by_cases hi : i < 2*T.m c+1
      · rw [W.block_at c B j ⟨i,hi⟩]
        exact B.coordinate _
      rw [coeff_eq_zero_of_natDegree_lt ((W.block_degree c B j).trans_lt (by omega))]
      exact B.A.zero_mem
    intro i
    by_cases hi : i < 2*T.m c+1
    · rw [W.block_at c B j ⟨i,hi⟩]
      exact B.D.nonnegative _
    rw [coeff_eq_zero_of_natDegree_lt ((W.block_degree c B j).trans_lt (by omega))]
    exact B.D.zero _

theorem expanded (j : Fin 2) :
    ((W.motion c B j).initial : PowerSeries B.K) = move (B.raw (W.weight c)) j := by
  ext i
  rw [Polynomial.coeff_coe]
  have h := (W.motion c B j).recover i
  change (W.block c B j).coeff i = B.r^min (i*W.den c) (W.cap j) *
    (W.motion c B j).initial.coeff i at h
  apply mul_left_cancel₀ (pow_ne_zero (min (i*W.den c) (W.cap j)) B.value.nz)
  rw [← h]
  by_cases hi : i < 2*T.m c+1
  · rw [W.block_at c B j ⟨i,hi⟩,move_at _ j ⟨i,hi⟩]
    exact (mul_inv_cancel_left₀ (pow_ne_zero _ B.value.nz) _).symm
  rw [coeff_eq_zero_of_natDegree_lt ((W.block_degree c B j).trans_lt (by omega)),
    move_after _ j (show 2*T.m c < i by omega),mul_zero]

theorem starts {E : ℕ} (G : LocalData k d E (T.b c))
    (h : ∀ P ∈ G.equations (T.l c) (T.m c), MvPolynomial.aeval (B.raw (W.weight c)) P = 0)
    (j : Fin 2) : X^(T.l c) ∣ (W.motion c B j).table := by
  rw [X_pow_dvd_iff]
  intro i hi
  let u : Fin (2*T.m c+1) := ⟨i,by have := T.start c; omega⟩
  have he := h (MvPolynomial.X (j,u)) (Or.inr ⟨(j,u),hi,rfl⟩)
  rw [MvPolynomial.aeval_X] at he
  change (W.block c B j).coeff i = 0
  exact (W.block_at c B j u).trans
    ((mul_eq_zero.mp he).resolve_left (inv_ne_zero (pow_ne_zero _ B.value.nz)))

end Weights

end BeyondBox.PlaneGlobal
