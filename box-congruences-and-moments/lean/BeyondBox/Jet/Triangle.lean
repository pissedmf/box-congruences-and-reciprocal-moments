module

public import BeyondBox.Jet.Directions

/-!
# The triangular matrix for a change of derivation
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Classical

namespace BeyondBox.Jet

variable {F : Type*} [Field F] {m n : ℕ} {D B : Derivation ℤ F F}

namespace Direction

variable (U : Direction F)

def shift (B : Derivation ℤ F F) (c : ℕ → F) : ℕ → F
  | 0 => 0
  | k+1 => c k * B U.X

def row (B : Derivation ℤ F F) : ℕ → ℕ → F
  | 0, j => if j=0 then 1 else 0
  | k+1, j => B (row B k j) + U.shift B (row B k) j

theorem above (B : Derivation ℤ F F) (n j : ℕ) (h : n < j) :
    U.row B n j = 0 := by
  induction n generalizing j with
  | zero => simp [row,h.ne']
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [row,shift,ih j (by omega),ih (j+1) (by omega),map_zero,zero_mul,zero_add]

theorem diagonal (B : Derivation ℤ F F) (n : ℕ) :
    U.row B n n = (B U.X)^n := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [row,shift,ih,U.above _ _ _ (Nat.lt_succ_self _),map_zero,zero_add,pow_succ]

theorem expansion {u : F} (hu : U.Tangent u) (hB : B ∈ U.allowed) (n : ℕ) :
    jet B n u = ∑ i ∈ range (n+1), U.row B n i * jet U.delta i u := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [step,ih,map_sum]
    simp only [row,add_mul,sum_add_distrib,Derivation.leibniz,smul_eq_mul]
    rw [sum_range_succ (fun i => B (U.row B n i) * jet U.delta i u),
      U.above _ n _ (Nat.lt_succ_self _),map_zero,zero_mul,add_zero,
      sum_range_succ' (fun i => U.shift B (U.row B n) i * jet U.delta i u),
      shift,zero_mul,add_zero]
    conv_rhs => rw [add_comm]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro i _
      rw [shift,step,(hu.all i) B hB,mul_assoc]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)

end Direction

end BeyondBox.Jet
