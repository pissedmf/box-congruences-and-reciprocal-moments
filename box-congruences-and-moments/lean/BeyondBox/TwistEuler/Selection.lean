module

public import BeyondBox.TwistEuler.Assignment

/-!
# Finite logarithmic selections for the prime profiles
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistEuler

open TwistDirections Real

variable {n : ℕ} {S : Finset ℕ}

theorem finite_modulus (M : ℕ) : {q : P n S | m q = M}.Finite := by
  let f (q : P n S) := fun p : ↥M.primeFactors => (q.val p).i
  refine Set.Finite.of_injOn (f := f) (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_
    (Set.finite_univ)
  intro q hq q' hq' he
  change m q = M at hq
  change m q' = M at hq'
  apply uniqueness_of_m_and_good_indices (hq.trans hq'.symm)
  intro p hp _
  rw [hq] at hp
  exact congrFun he ⟨p,hp⟩

theorem finite_le (M : ℕ) : {q : P n S | m q ≤ M}.Finite := by
  refine (Set.finite_iUnion (fun i : Fin (M+1) =>
    finite_modulus (n := n) (S := S) i.val)).subset ?_
  exact fun q hq => Set.mem_iUnion.mpr ⟨⟨m q,Nat.lt_succ_of_le hq⟩,rfl⟩

def inRegion (S : Finset ℕ) (J : Finset (Fin (n+1))) (L c δ X : ℝ) : Set (P n S) :=
  {q | exponents mi X q ∈ region J L c ∧ (m0 q:ℝ) ≤ X^δ}

theorem finite_inRegion (S : Finset ℕ) (J : Finset (Fin (n+1))) (L c δ X : ℝ)
    (hX : 1 < X) : (inRegion S J L c δ X).Finite := by
  refine (finite_le ⌊exp ((δ+L)*log X)⌋₊).subset ?_
  intro q hq
  obtain ⟨⟨⟨-,hs⟩,-⟩,hb⟩ := hq
  have h0 : 0 < (m0 q:ℝ) := by exact_mod_cast m0_pos q
  have hi (i : Fin (n+1)) : 0 < (mi q i:ℝ) := by exact_mod_cast mi_pos q i
  have hp : 0 < (m q:ℝ) := by exact_mod_cast m_pos q
  apply Nat.le_floor
  rw [← log_le_iff_le_exp hp, m, modulus, Nat.cast_mul, Nat.cast_prod, log_mul h0.ne'
    (prod_ne_zero_iff.mpr (fun i _ => (hi i).ne')), log_prod (fun i _ => (hi i).ne'),
    add_mul]
  apply add_le_add
  · have hh := log_le_log h0 hb
    rw [log_rpow (zero_lt_one.trans hX)] at hh
    exact hh
  · unfold total exponents at hs
    rw [← sum_div] at hs
    exact (div_le_iff₀ (log_pos hX)).mp hs

def select (S : Finset ℕ) (J : Finset (Fin (n+1))) (L c δ X : ℝ) : Finset (P n S) :=
  if h : 1 < X then (finite_inRegion S J L c δ X h).toFinset else ∅

theorem mem_select (S : Finset ℕ) (J : Finset (Fin (n+1))) (L c δ X : ℝ)
    (hX : 1 < X) (q : P n S) :
    q ∈ select S J L c δ X ↔ exponents mi X q ∈ region J L c ∧ (m0 q:ℝ) ≤ X^δ := by
  simp [select,hX,inRegion]

end BeyondBox.TwistEuler
