module

public import BeyondBox.TwistRank.Lines
public import BeyondBox.TwistRank.Saturation

/-!
# Finiteness and generic freeness of the projective stabilizer
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.TwistRank

namespace Mobius

variable {G A K : Type*} [Field K] [CharZero K]

theorem cross_degree (M N : Mobius) : (M.num*N.den-N.num*M.den).natDegree ≤ 2 := by
  have aux (a b : ℚ) : (C a * X + C b).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X])
    · rw [natDegree_C]; decide
  unfold num den
  exact (natDegree_sub_le ..).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add (aux _ _) (aux _ _)))
    (natDegree_mul_le.trans (Nat.add_le_add (aux _ _) (aux _ _))))

/-- In a chart with at most one branch at infinity, a genus-two or higher branch locus
contains at least three distinct finite points. Restriction to these
points detects each transformation by a polynomial of degree at most two. -/
theorem finite_stabilizer (M : G → Mobius)
    (distinct : ∀ i j, i ≠ j → (M i).num*(M j).den ≠ (M j).num*(M i).den)
    (B : Finset K) (hB : 3 ≤ #B) {U : Type*} [Finite U] (action : G → ↥B → U)
    (hact : ∀ i j (t : ↥B), action i t = action j t →
      (M i).num.eval₂ (algebraMap ℚ K) (t : K) * (M j).den.eval₂ (algebraMap ℚ K) (t : K) =
      (M j).num.eval₂ (algebraMap ℚ K) (t : K) * (M i).den.eval₂ (algebraMap ℚ K) (t : K)) : Finite G := by
  refine Finite.of_injective action ?_
  intro i j hij
  by_contra hne
  let p := (M i).num*(M j).den-(M j).num*(M i).den
  let q := p.map (algebraMap ℚ K)
  have hi := (algebraMap ℚ K).injective
  have hq : q ≠ 0 := by
    intro he
    have hp : p = 0 := Polynomial.map_injective _ hi (he.trans (Polynomial.map_zero _).symm)
    exact distinct i j hne (sub_eq_zero.mp hp)
  have hr : B.val ⊆ q.roots := by
    intro t ht
    let x : ↥B := ⟨t,ht⟩
    apply (mem_roots hq).mpr
    change (p.map (algebraMap ℚ K)).eval (x : K) = 0
    rw [eval_map]
    unfold p
    rw [eval₂_sub,eval₂_mul,eval₂_mul,sub_eq_zero]
    exact hact i j x (congrFun hij x)
  have hd : q.natDegree ≤ 2 := (natDegree_map_eq_of_injective hi _).le.trans (cross_degree _ _)
  exact (show ¬3 ≤ 2 by decide) (hB.trans ((card_le_degree_of_subset_roots hr).trans hd))

/-- The chart may omit the finite orbit through infinity. The coordinate
map has finite fibers since one keeps only primitive representatives. -/
theorem finite_signed_fixed (M : G → Mobius)
    (distinct : ∀ i j, i ≠ j → (M i).num*(M j).den ≠ (M j).num*(M i).den)
    (act : Bool × G → A → A) (t : A → ℚ)
    (fibers : ∀ S : Set ℚ, S.Finite → (t ⁻¹' S).Finite)
    (hact : ∀ i x, (M i.2).At (t x) (t (act i x)))
    (sign : ∀ i x, act (false,i) x ≠ act (true,i) x)
    (i j : Bool × G) (hne : i ≠ j) : {x | act i x = act j x}.Finite := by
  by_cases hd : i.2 = j.2
  · have he : {x | act i x = act j x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.notMem_empty,iff_false]
      rcases i with ⟨b,g⟩
      rcases j with ⟨c,k⟩
      change g = k at hd
      subst k
      cases b <;> cases c
      · exact (hne rfl).elim
      · exact sign g x
      · exact (sign g x).symm
      · exact (hne rfl).elim
    rw [he]
    exact Set.finite_empty
  refine (fibers _ ((M i.2).finite_agreement (M j.2) (distinct _ _ hd))).subset ?_
  intro x hx
  change act i x = act j x at hx
  exact ⟨t (act i x),hact i x,by rw [hx]; exact hact j x⟩

end Mobius
end BeyondBox.TwistRank
