module

public import BeyondBox.DigitPath.Select

/-!
# A path selected by finite tests has finitely many violations
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


namespace Law

variable {ι : Type*} {A : Law} {T : ι → Ticket} {trunc : ℕ → Finset ι}

def spent (T : ι → Ticket) (f : ℕ → ℕ) (n : ℕ) (G : Finset ι) : ℚ :=
  ∑ i ∈ G, if (T i).depth < n ∧ Hit f (T i) then 1 else 0

theorem charge_step (A : Law) (T : ι → Ticket) (g : Node → ℕ)
    (hg : ∀ v, A.Legal v → g v ∈ A.kids v) (n : ℕ) (G : Finset ι) :
    spent T (A.digits g) (n+1) G = spent T (A.digits g) n G +
      (∑ k ∈ G, A.now (T k) (A.walk g n)) / (A.walk g n).mass := by
  have hp := (A.walk_valid g hg n).mass_pos
  rw [spent,spent,Finset.sum_div,← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases he : n = (T i).depth
  · simp [now,walk_level,← he,costAt,walk_frame,Hit,rat,ite_div,div_self hp.ne']
  have hv : (T i).depth < n+1 ↔ (T i).depth < n := by omega
  simp [now,walk_level,he,hv]

def capital (A : Law) (T : ι → Ticket) (trunc : ℕ → Finset ι) : ℚ :=
  A.forecast T (trunc 0) root + 1

theorem Tail.bound (ht : A.Tail T trunc) (n : ℕ) (G F : Finset ι) :
    spent T (A.select T trunc) n G +
      A.forecast T F (A.walk (A.choose T trunc) n) ≤
        A.capital T trunc + 1 - (1/2:ℚ)^n := by
  induction n generalizing F with
  | zero =>
    have hh := ht.control Legal.root 0 F
    simp only [spent,Nat.not_lt_zero,false_and,ite_false,sum_const_zero,zero_add,walk,
      capital,pow_zero]
    have he : root.mass = 1 := rfl
    rw [he,pow_zero,div_one] at hh
    linarith
  | succ n ih =>
    let v := A.walk (A.choose T trunc) n
    have h := A.walk_valid (A.choose T trunc) (fun v _ => (A.choose_spec T trunc v).1) n
    have hv := ht.one_step h F G
    rw [walk_level] at hv
    have hu := ih (G ∪ trunc (A.precision v))
    rw [select,charge_step A T _ (fun v _ => (A.choose_spec T trunc v).1),walk]
    unfold select at hu
    unfold v at hu
    rw [pow_succ] at hv ⊢
    linarith

theorem Tail.finite_cost (ht : A.Tail T trunc) (G : Finset ι)
    (h : ∀ i ∈ G, Hit (A.select T trunc) (T i)) :
    (G.card:ℚ) ≤ A.capital T trunc + 1 := by
  let n := G.sup (fun i => (T i).depth) + 1
  have hs : spent T (A.select T trunc) n G = G.card := by
    unfold spent
    rw [sum_congr rfl (g:=fun _ => (1:ℚ)) (fun i hi => ite_eq_left
      (And.intro (Nat.lt_succ_of_le (le_sup (f:=fun i => (T i).depth) hi)) (h i hi)))]
    simp
  have hh := ht.bound n G ∅
  rw [hs,forecast,sum_empty,zero_div,add_zero] at hh
  exact hh.trans (sub_le_self _ (by positivity))

theorem Tail.finite (ht : A.Tail T trunc) :
    {i | Hit (A.select T trunc) (T i)}.Finite := by
  by_contra hn
  obtain ⟨n,hn'⟩ := exists_nat_gt (A.capital T trunc + 1)
  obtain ⟨G,hG,hc⟩ := Set.Infinite.exists_subset_card_eq (s:={i | Hit (A.select T trunc) (T i)})
    hn n
  have hh := ht.finite_cost G (fun i hi => hG hi)
  rw [hc] at hh
  exact hn'.not_ge hh

end Law

end BeyondBox.DigitPath
