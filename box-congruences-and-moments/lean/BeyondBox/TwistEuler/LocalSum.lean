module

public import BeyondBox.TwistEuler.LocalFactor

/-!
# Summing over all powers and factor choices
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistEuler

open Real

variable {n : ℕ} {r : ℕ → Fin (n+1) → ℕ} {R : ℕ → ℕ → ℕ} {S : Finset ℕ} {p : ℕ}

private def stateEquiv (n : ℕ) : Unit ⊕ (Fin (n+1) × ℕ) ≃ State n where
  toFun
    | .inl _ => .off
    | .inr (i,k) => .on i k
  invFun
    | .off => .inl ()
    | .on i k => .inr (i,k)
  left_inv u := by rcases u with (_|⟨i,k⟩) <;> rfl
  right_inv u := by cases u <;> rfl

private theorem hasSum_states {f : State n → ℝ} (hf : 0 ≤ f) (h0 : f 0 = 1)
    {g : Fin (n+1) → ℝ} (hg : ∀ i, HasSum (fun k => f (.on i k)) (g i)) :
    HasSum f (1 + ∑ i, g i) := by
  apply (stateEquiv n).hasSum_iff.mp
  apply HasSum.sum
  · change HasSum (fun _ : Unit => f 0) 1
    simp [h0]
  let a : Fin (n+1) × ℕ → ℝ := fun u => f (.on u.1 u.2)
  change HasSum a (∑ i, g i)
  have hs : Summable a := (summable_prod_of_nonneg (f := a) (fun _ => hf _)).mpr
    ⟨fun i => (hg i).summable, (hasSum_fintype _).summable⟩
  rw [hs.hasSum_iff,hs.tsum_prod,tsum_fintype]
  exact sum_congr rfl fun i _ => (hg i).tsum_eq

theorem Bounds.local_hasSum (h : Bounds r R S) (e : Bool) (ν : ℝ) (hν : ν < 1)
    (s : Fin (n+1) → ℝ) (ht : ∀ i, 0 < s i) (p : ℕ) :
    HasSum (localTerm r R S e ν s p) (G r R S e ν p s) := by
  have hf := h.localTerm_nonneg e ν s p
  have h0 := localTerm_zero (r := r) (R := R) (S := S) e ν s p
  by_cases hp : p.Prime
  · by_cases hs : p ∈ S
    · let g : Fin (n+1) → ℝ := fun i => if i = 0 then ∑' k, badTerm r R S e ν p k else 0
      have he : G r R S e ν p s = 1 + ∑ i, g i := by simp [G,hp,hs,g,badMass]
      rw [he]
      refine hasSum_states hf h0 ?_
      intro i
      simp_rw [localTerm_bad e ν hp hs]
      by_cases hi : i = 0
      · simpa only [g,ite_eq_left hi] using (h.badTerm_summable e ν hp hs hν).hasSum
      simp [hi,g]
    rw [G,ite_eq_left hp,ite_eq_right hs,beta,mul_sum]
    refine hasSum_states hf h0 ?_
    intro i
    simp_rw [localTerm_good e ν hp hs s ht i]
    have hg := hasSum_geometric_of_lt_one (x_nonneg p (s i)) (x_lt_one hp (s i))
    have hmul := hg.mul_left (theta r R S e p * r p i * x p (s i))
    convert hmul using 1
    · funext k; rw [pow_succ]; ring
    · ring
  rw [G,ite_eq_right hp,show (1:ℝ) = 1 + ∑ _ : Fin (n+1), (0:ℝ) by simp]
  refine hasSum_states hf h0 ?_
  intro i
  have hn (k : ℕ) : State.on i k ≠ 0 := by intro hh; cases hh
  simp [localTerm,hn,Valid,hp]

end BeyondBox.TwistEuler
