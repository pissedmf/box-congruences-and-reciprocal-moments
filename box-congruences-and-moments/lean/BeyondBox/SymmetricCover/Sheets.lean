module

public import BeyondBox.SymmetricCover.Cubic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Fin

/-!
# All six sheets as an ordered-root torsor
-/

@[expose] public section

noncomputable section

open Polynomial Function
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {K : Type*} [Field K] {a : K}

theorem ordered_exists [IsAlgClosed K] (a : K) : ∃ z : K × K × K, Ordered a z := by
  have hdeg : (X ^ 3 - C a * X - C a).degree = 3 := by compute_degree!
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (X ^ 3 - C a * X - C a)
    (by rw [hdeg]; norm_num)
  have hdeg' : (X ^ 2 + C r * X + C (r ^ 2 - a)).degree = 2 := by compute_degree!
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (X ^ 2 + C r * X + C (r ^ 2 - a))
    (by rw [hdeg']; norm_num)
  simp only [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_add, eval_mul, eval_X, eval_C] at hr hs
  refine ⟨(r, s, -(r + s)), ?_, ?_, ?_⟩
  · dsimp
    ring
  · linear_combination -hs
  · linear_combination hr - r * hs

def entry (z : K × K × K) (i : Fin 3) : K :=
  if i = 0 then z.1 else if i = 1 then z.2.1 else z.2.2

def relabel (z : K × K × K) (e : Equiv.Perm (Fin 3)) : K × K × K :=
  (entry z (e 0), entry z (e 1), entry z (e 2))

omit [Field K] in
theorem entry_relabel (z : K × K × K) (e : Equiv.Perm (Fin 3)) (i : Fin 3) :
    entry (relabel z e) i = entry z (e i) := by
  fin_cases i <;> rfl

omit [Field K] in
theorem entry_ext {z w : K × K × K} (h : ∀ i, entry z i = entry w i) : z = w :=
  Prod.ext (h 0) (Prod.ext (h 1) (h 2))

theorem Ordered.injective {z : K × K × K} (h : Ordered a z)
    (ha : a ≠ 0) (hd : 4 * a - 27 ≠ 0) : Injective (entry z) := by
  have hn := mul_ne_zero (pow_ne_zero 2 ha) hd
  rw [← h.vandermonde] at hn
  simp only [mul_ne_zero_iff, pow_ne_zero_iff (by decide : (2 : ℕ) ≠ 0), sub_ne_zero] at hn
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hn
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (h₁ hij).elim | exact (h₂ hij).elim | exact (h₃ hij).elim |
      exact (h₁ hij.symm).elim | exact (h₂ hij.symm).elim | exact (h₃ hij.symm).elim

theorem Ordered.relabel [CharZero K] {z : K × K × K} (h : Ordered a z)
    (e : Equiv.Perm (Fin 3)) : Ordered a (relabel z e) := by
  have hs := Equiv.sum_comp e (entry z)
  have hp := Equiv.prod_comp e (entry z)
  have ht := Equiv.sum_comp e (fun i => (entry z i) ^ 2)
  simp only [Fin.sum_univ_three, Fin.prod_univ_three] at hs hp ht
  refine ⟨hs.trans h.1, ?_, hp.trans h.2.2⟩
  have hq : entry z 0 * entry z 1 + entry z 0 * entry z 2 + entry z 1 * entry z 2 = -a :=
    h.2.1
  have he := congrArg (fun x : K => x ^ 2) hs
  apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
  unfold SymmetricCover.relabel
  dsimp only at he ⊢
  linear_combination he - ht + 2 * hq

theorem Ordered.split {z : K × K × K} (h : Ordered a z) (x : K) :
    x ^ 3 - a * x - a = (x - z.1) * (x - z.2.1) * (x - z.2.2) := by
  linear_combination x ^ 2 * h.1 - x * h.2.1 + h.2.2

theorem Ordered.entry_match {z w : K × K × K} (h : Ordered a z) (g : Ordered a w)
    (i : Fin 3) : ∃ j, entry z j = entry w i := by
  have e : (entry w i - z.1) * (entry w i - z.2.1) * (entry w i - z.2.2) = 0 := by
    rw [← h.split, g.split]
    fin_cases i <;> simp [entry]
  simp only [mul_eq_zero, sub_eq_zero] at e
  rcases e with (e | e) | e
  · exact ⟨0, e.symm⟩
  · exact ⟨1, e.symm⟩
  · exact ⟨2, e.symm⟩

/-- Choosing any ordering identifies the whole fibre with the symmetric group. -/
def orderingEquiv [CharZero K] {z : K × K × K} (h : Ordered a z)
    (ha : a ≠ 0) (hd : 4 * a - 27 ≠ 0) :
    Equiv.Perm (Fin 3) ≃ {w // Ordered a w} :=
  Equiv.ofBijective (fun e => ⟨relabel z e, h.relabel e⟩) (by
    constructor
    · intro e p he
      apply Equiv.ext
      intro i
      apply h.injective ha hd
      rw [← entry_relabel, ← entry_relabel]
      exact congrArg (fun w => entry w i) (congrArg Subtype.val he)
    · rintro ⟨w, hw⟩
      choose p hp using h.entry_match hw
      have hinj : Injective p := by
        intro i j hij
        apply hw.injective ha hd
        rw [← hp, ← hp, hij]
      let e := Equiv.ofBijective p ⟨hinj, Finite.surjective_of_injective hinj⟩
      refine ⟨e, Subtype.ext (entry_ext fun i => ?_)⟩
      change entry (relabel z e) i = entry w i
      rw [entry_relabel]
      exact hp i)

theorem six_sheets [CharZero K] [IsAlgClosed K] (ha : a ≠ 0) (hd : 4 * a - 27 ≠ 0) :
    Nat.card {x // fibre a x} = 6 := by
  obtain ⟨z, hz⟩ := ordered_exists a
  rw [Nat.card_congr (chartEquiv a ha), ← Nat.card_congr (orderingEquiv hz ha hd),
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

end BeyondBox.SymmetricCover
