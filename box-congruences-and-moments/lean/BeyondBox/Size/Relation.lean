module

public import BeyondBox.Size.Jet

/-!
# Curve equation from a linearly growing family of directions
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {ι : Type} {K : Type} [Field K] {b c t v : ℝ} {r W : ℕ}

variable {U : Stream ι}

variable {V : Window U} {a : ℕ}

open Jet

local instance : Module ℤ U.Limit := AddCommGroup.toIntModule _

namespace Table

variable (T : Table V) (J : Direction U.Limit)

def Realizes : Prop :=
  ∀ W, ∀ j : T.Pick W, ∃ B ∈ J.allowed, B J.X = T.value j ∧
    V.HasCost B J.X 1 ∧ V.HasCost B J.Y 1

theorem singular (hg : U.Growing) (h : T.Realizes J) (n : ℕ)
    (hw : T.Wins (Direction.weight (n*n)) (n*n*(2*n))) :
    wronskian J.delta (J.entry n) = 0 := by
  apply T.vanish hg hw
  intro j
  obtain ⟨B,hB,hx,h₁,h₂⟩ := h _ j
  rw [← hx,mul_comm (wronskian _ _),← J.invariant hB _ (J.tangent_entry _)]
  apply Window.wronskian_short
  intro i k
  apply (((h₁.pow (Direction.exponents i 0)).mul
    (h₂.pow (Direction.exponents i 1))) k).mono
  simp only [mul_one]
  let p : Fin n × Fin n := finProdFinEquiv.symm i
  change p.1.val + p.2.val ≤ 2*n
  omega

theorem curve (hg : U.Growing) (h : T.Realizes J) (n : ℕ)
    (hw : T.Wins (Direction.weight (n*n)) (n*n*(2*n))) :
    ∃ P : MvPolynomial (Fin 2) U.Limit, P ≠ 0 ∧ P.totalDegree ≤ 2*n ∧
      (∀ e, J.delta (P.coeff e) = 0) ∧ MvPolynomial.eval J.XY P = 0 := by
  exact J.relation (T.singular J hg h n hw)

def Many (C : ℕ) : Prop :=
  ∀ᶠ i in U.l, 0 < T.r i ∧ V.l i + V.u i ≤ T.r i*C

theorem wins {C : ℕ} (h : T.Many C) (hW : a*C < W) : T.Wins W a := by
  filter_upwards [h] with i hi
  calc
    _ ≤ a * (T.r i * C) := Nat.mul_le_mul_left _ hi.2
    _ = T.r i * (a*C) := mul_left_comm _ _ _
    _ < _ := Nat.mul_lt_mul_of_pos_left hW hi.1

theorem enough (C n : ℕ) (h : n = 4*C+3) :
    n*n*(2*n)*C < Direction.weight (n*n) := by
  subst n
  apply Nat.lt_of_mul_lt_mul_right (a := 2)
  rw [Direction.weight_twice]
  generalize hn : 4*C+3 = n
  have hp : 0 < n := by omega
  have he : 2*n*C*2 < n*n-1 := by
    rw [show 2*n*C*2 = n*(4*C) by ring]
    rw [show 4*C = n - 3 by omega,Nat.mul_sub]
    have : n * 3 ≤ n * n := Nat.mul_le_mul_left n (by omega)
    omega
  rw [mul_assoc (n*n),mul_assoc (n*n)]
  exact Nat.mul_lt_mul_of_pos_left he (Nat.mul_pos hp hp)

theorem bounded {C : ℕ} (hg : U.Growing) (h : T.Realizes J) (hc : T.Many C) :
    ∃ P : MvPolynomial (Fin 2) U.Limit, P ≠ 0 ∧ P.totalDegree ≤ 2*(4*C+3) ∧
      (∀ e, J.delta (P.coeff e) = 0) ∧ MvPolynomial.eval J.XY P = 0 :=
  T.curve J hg h _ (T.wins hc (enough C _ rfl))

end Table

end BeyondBox.Size
