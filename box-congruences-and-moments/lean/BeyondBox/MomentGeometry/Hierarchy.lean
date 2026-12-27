module

public import BeyondBox.MomentGeometry.Lines
public import BeyondBox.MomentGeometry.Motion

/-!
# Nonzero tests by descending through the coordinate subsets
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.MomentGeometry

variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Field L] {t : ℕ}
  {a b : ℕ} {k : Fin t → ℕ} {I : Finset ι} {P : MvPolynomial ι L}

/-- All values used for freezing are fixed before the partition is chosen. -/
def atPoint (P : MvPolynomial ι L) : ι → L :=
  if h : ∃ x, eval x P ≠ 0 then h.choose else 0

omit [Fintype ι] [DecidableEq ι] in
theorem atPoint_ne [Infinite L] (hp : P ≠ 0) : eval (atPoint P) P ≠ 0 := by
  rw [atPoint,dite_eq_left (witness hp)]
  exact (witness hp).choose_spec

def trim (P : MvPolynomial ι L) (j : ι) := freeze P j (atPoint P j)

omit [Fintype ι] in
theorem trim_ne [Infinite L] (hp : P ≠ 0) (j : ι) : trim P j ≠ 0 := by
  have h := atPoint_ne hp
  intro hz
  have he := congrArg (eval (atPoint P)) hz
  rw [trim,freeze_eval,Function.update_eq_self,map_zero] at he
  exact h he

def tower (P : MvPolynomial ι L) : ℕ → Finset ι → MvPolynomial ι L
  | 0, _ => P
  | n+1, I => ∏ j ∈ Iᶜ, trim (tower P n (insert j I)) j

/-- The test on I is obtained after exactly as many specializations as
there are omitted indices. -/
def test (P : MvPolynomial ι L) (I : Finset ι) := tower P Iᶜ.card I

theorem smaller {j : ι} (hj : j ∈ Iᶜ) :
    (insert j I)ᶜ.card + 1 = Iᶜ.card := by
  have h := card_le_univ (insert j I)
  rw [card_compl,card_compl,card_insert_of_notMem (mem_compl.mp hj)]
  rw [card_insert_of_notMem (mem_compl.mp hj)] at h
  omega

theorem test_step (P : MvPolynomial ι L) (hi : Iᶜ.Nonempty) :
    test P I = ∏ j ∈ Iᶜ, trim (test P (insert j I)) j := by
  have hp := card_pos.mpr hi
  rw [test,show Iᶜ.card = Iᶜ.card - 1 + 1 by omega,tower]
  refine prod_congr rfl fun j hj => ?_
  rw [test,show (insert j I)ᶜ.card = Iᶜ.card - 1 by have := smaller hj; omega]

theorem extension {x : ι → L} (hx : eval x (test P I) ≠ 0) {j : ι} (hj : j ∈ Iᶜ) :
    ∃ z, eval (Function.update x j z) (test P (insert j I)) ≠ 0 := by
  rw [test_step P ⟨j,hj⟩,map_prod] at hx
  have he := prod_ne_zero_iff.mp hx j hj
  rw [trim,freeze_eval] at he
  exact ⟨_,he⟩

structure Valid (k : Fin t → ℕ) (a b : ℕ) (I : Finset ι) (P : MvPolynomial ι L) : Prop where
  ne : P ≠ 0
  degree : P.totalDegree ≤ b * (Fintype.card ι + 1) ^ Iᶜ.card
  depends : ∀ x y, (∀ i ∈ I, x i = y i) → eval x P = eval y P
  excludes : ∀ x, eval x P ≠ 0 → ¬ Motion k a I x

theorem descend [Infinite L] (hi : Iᶜ.Nonempty)
    (ih : ∀ j ∈ Iᶜ, Valid k a b (insert j I) (test P (insert j I))) :
    Valid k a b I (test P I) := by
  constructor
  · rw [test_step P hi]
    exact prod_ne_zero_iff.mpr fun j hj => trim_ne (ih j hj).ne j
  · rw [test_step P hi]
    refine (totalDegree_finsetProd _ _).trans ((sum_le_sum
      (g := fun _ => b * (Fintype.card ι + 1) ^ (Iᶜ.card - 1)) fun j hj => ?_).trans ?_)
    · have h := smaller hj
      rw [← show (insert j I)ᶜ.card = Iᶜ.card - 1 by omega]
      exact (freeze_degree _ _ _).trans (ih j hj).degree
    · have h := card_pos.mpr hi
      rw [sum_const,smul_eq_mul,mul_comm Iᶜ.card]
      refine (Nat.mul_le_mul_left _ ((card_le_univ Iᶜ).trans (Nat.le_succ _))).trans_eq ?_
      rw [mul_assoc,← pow_succ,show Iᶜ.card - 1 + 1 = Iᶜ.card by omega]
  · intro x y hxy
    rw [test_step P hi,map_prod,map_prod]
    refine prod_congr rfl fun j hj => ?_
    rw [trim,freeze_eval,freeze_eval]
    refine (ih j hj).depends _ _ fun i h => ?_
    rcases mem_insert.mp h with rfl|h
    · simp
    have hne : i ≠ j := fun e => mem_compl.mp hj (e ▸ h)
    rw [Function.update_of_ne hne,Function.update_of_ne hne,hxy _ h]
  · intro x hx hm
    obtain ⟨j,hj⟩ := hi
    obtain ⟨z,hz⟩ := extension hx hj
    exact (ih j hj).excludes _ hz (hm.pad (mem_compl.mp hj) z)

theorem tests [Infinite L] (hp : P ≠ 0) (hb : P.totalDegree ≤ b)
    (hm : ∀ x, Motion k a univ x → eval x P = 0) (I : Finset ι) :
    Valid k a b I (test P I) := by
  suffices h : ∀ n : ℕ, ∀ S : Finset ι, Sᶜ.card ≤ n → Valid k a b S (test P S) from
    h _ I le_rfl
  have full : Valid k a b univ (test P univ) := by
    simp only [test,compl_univ,card_empty,tower]
    exact ⟨hp,by simpa using hb, fun x y h => congrArg (fun z => eval z P)
      (funext fun i => h i (mem_univ _)),fun x hx h => hx (hm x h)⟩
  intro n
  induction n with
  | zero =>
    intro S hs
    rw [card_compl] at hs
    rw [(card_eq_iff_eq_univ S).mp (by have := card_le_univ S; omega)]
    exact full
  | succ n ih =>
    intro S hs
    rcases eq_empty_or_nonempty Sᶜ with h|h
    · rw [(compl_eq_empty_iff S).mp h]
      exact full
    exact descend h fun j hj => ih _ (by have := smaller hj; omega)

end BeyondBox.MomentGeometry
