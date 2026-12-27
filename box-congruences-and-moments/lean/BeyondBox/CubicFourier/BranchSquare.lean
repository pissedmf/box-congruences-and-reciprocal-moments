module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.Ring

/-!
# Private odd factors force independence of square classes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open Polynomial

variable {k K I B : Type*} [Field k] [Field K] [Algebra k[X] K] [IsFractionRing k[X] K]

theorem nonsquare_odd (P : k[X]) (a : k) (ho : Odd (P.rootMultiplicity a)) :
    ¬IsSquare (algebraMap k[X] K P) := by
  rintro ⟨x,hx⟩
  obtain ⟨u,v,hv,he⟩ := IsFractionRing.div_surjective k[X] x
  have hv' : v ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hv
  have hi := IsFractionRing.injective k[X] K
  have hne : algebraMap k[X] K v ≠ 0 := (map_ne_zero_iff _ hi).mpr hv'
  have eq : P * (v * v) = u * u := by
    apply hi
    rw [map_mul, map_mul, map_mul, hx, ← he, div_mul_div_comm, div_mul_cancel₀ _
      (mul_ne_zero hne hne)]
  have hp : P ≠ 0 := by
    rintro rfl
    rw [rootMultiplicity_zero] at ho
    exact Nat.not_odd_zero ho
  have hq := mul_ne_zero hp (mul_ne_zero hv' hv')
  have hu : u * u ≠ 0 := eq ▸ hq
  have e := congrArg (Polynomial.rootMultiplicity a) eq
  rw [rootMultiplicity_mul hq, rootMultiplicity_mul (mul_ne_zero hv' hv'),
    rootMultiplicity_mul hu] at e
  obtain ⟨m,hm⟩ := ho
  omega

theorem private_odd (P : I → k[X])
    (h : ∀ i, ∃ a n Q, Odd n ∧ P i = Q * (X - C a) ^ n ∧ Q.eval a ≠ 0 ∧
      ∀ j, j ≠ i → (P j).eval a ≠ 0)
    (s : Finset I) (hs : s.Nonempty) :
    ¬IsSquare (∏ i ∈ s, algebraMap k[X] K (P i)) := by
  classical
  obtain ⟨i,hi⟩ := hs
  obtain ⟨a,n,Q,hodd,hP,hQ,hj⟩ := h i
  rw [← map_prod, ← Finset.prod_erase_mul s P hi, hP, ← mul_assoc]
  apply nonsquare_odd _ a
  have hn : ((∏ j ∈ s.erase i, P j) * Q).eval a ≠ 0 := by
    rw [eval_mul, eval_prod]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j h' => hj j (mem_erase.mp h').1) hQ
  have hn' : (∏ j ∈ s.erase i, P j) * Q ≠ 0 := by
    intro e
    rw [e, eval_zero] at hn
    exact hn rfl
  rw [rootMultiplicity_mul_X_sub_C_pow hn', rootMultiplicity_eq_zero hn, zero_add]
  exact hodd

/-- A line factor for each sheet and the other nonzero factors of its
discriminant. The distinguished slope can be the same for all sheets. -/
theorem independent_lines [Fintype B] (r : I → B → k) (m : B → ℕ)
    (c : I → k) (hc : ∀ i, c i ≠ 0)
    (b : B) (ho : Odd (m b)) (sep : ∀ i j d, r i b = r j d → i = j ∧ b = d)
    (s : Finset I) (hs : s.Nonempty) :
    ¬IsSquare (∏ i ∈ s, algebraMap k[X] K
      (C (c i) * ∏ d, (X - C (r i d)) ^ m d)) := by
  classical
  apply private_odd (fun i => C (c i) * ∏ d, (X - C (r i d)) ^ m d) _ s hs
  intro i
  refine ⟨r i b,m b,C (c i) * ∏ d ∈ (univ.erase b), (X - C (r i d)) ^ m d,ho,?_,?_,?_⟩
  · rw [mul_assoc, Finset.prod_erase_mul _ _ (mem_univ b)]
  · rw [eval_mul, eval_C, eval_prod]
    refine mul_ne_zero (hc i) (Finset.prod_ne_zero_iff.mpr (fun d hd => ?_))
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun e => (mem_erase.mp hd).1 (sep i i d e).2.symm))
  · intro j hj
    rw [eval_mul, eval_C, eval_prod]
    refine mul_ne_zero (hc j) (Finset.prod_ne_zero_iff.mpr (fun d _ => ?_))
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun e => hj (sep i j d e).1.symm))

end BeyondBox.CubicFourier
