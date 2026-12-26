module

public import BeyondBox.Pairs.Buckets

/-!
# All orders of a fixed selection of primes
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open BeyondBox.Pairs.Fourier Divisor

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Buckets

variable (D : Buckets ι) (n : ι → ℕ)

abbrev Orders := ∀ j, Equiv.Perm (Fin (n j))

def permute (w : D.Sample n) (e : Orders n) : D.Sample n := fun j i => w j (e j i)

theorem number : Fintype.card (Orders n) = ∏ j, (n j).factorial := by
  rw [Fintype.card_pi]
  exact prod_congr rfl fun j _ => by rw [Fintype.card_perm,Fintype.card_fin]

omit [DecidableEq ι] in
theorem unchanged (w : D.Sample n) (e : Orders n) :
    D.output n (D.permute n w e) = D.output n w := by
  unfold output item
  rw [Fintype.prod_sigma,Fintype.prod_sigma]
  exact prod_congr rfl fun j _ => Equiv.prod_comp (e j) (fun i => (w j i).val)

omit [DecidableEq ι] in
theorem retained {w : D.Sample n} (h : Function.Injective (D.picked n w)) (e : Orders n) :
    Function.Injective (D.picked n (D.permute n w e)) := by
  rintro ⟨j,i⟩ ⟨k,l⟩ he
  have hh := h (a₁ := ⟨j,e j i⟩) (a₂ := ⟨k,e k l⟩) he
  obtain rfl : j = k := congrArg Sigma.fst hh
  have hi : e j i = e j l := by simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using hh
  rw [(e j).injective hi]

omit [DecidableEq ι] in
theorem distinct {w : D.Sample n} (h : Function.Injective (D.picked n w)) :
    Function.Injective (D.permute n w) := by
  intro e f he
  funext j
  apply Equiv.ext
  intro i
  have hi := congrArg (fun w : D.Sample n => D.picked n w ⟨j,i⟩) he
  have hm : (⟨j,e j i⟩ : Slot n) = ⟨j,f j i⟩ := h hi
  simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using hm

def represented (m : ℕ) := ∃ w : D.Sample n,
  Function.Injective (D.picked n w) ∧ D.output n w = m

omit [DecidableEq ι] in
theorem collect {s : Finset ℕ} (hs : ∀ m ∈ s, D.represented n m) :
    ∃ f : (↥s × Orders n) → D.Sample n, Function.Injective f ∧
      ∀ t, Function.Injective (D.picked n (f t)) ∧ D.output n (f t) = t.1.val := by
  choose w hw he using fun m : s => hs m.val m.property
  let f (t : ↥s × Orders n) := D.permute n (w t.1) t.2
  have ho (t) : D.output n (f t) = t.1.val := (D.unchanged n _ _).trans (he _)
  refine ⟨f,?_,fun t => ⟨D.retained n (hw _) _,ho t⟩⟩
  rintro ⟨m,e⟩ ⟨k,l⟩ h
  obtain rfl : m = k := Subtype.ext
    ((ho (m,e)).symm.trans ((congrArg (D.output n) h).trans (ho (k,l))))
  exact Prod.ext rfl (D.distinct n (hw m) h)

end Buckets

end BeyondBox.Pairs
