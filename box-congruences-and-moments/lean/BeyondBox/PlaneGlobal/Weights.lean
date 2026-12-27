module

public import BeyondBox.PlaneGlobal.Original

/-!
# One denominator for all weights and all contact lengths
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.PlaneDeformation BeyondBox.FibreFamily
open scoped Classical

namespace BeyondBox.PlaneGlobal

variable {k : Type} [Field k] {γ : Fin 2 → ℝ} {δ : ℝ}

private theorem numerator {x : ℝ} (h : 0 < x) (hq : ∃ q : ℚ, x = q) :
    ∃ a b : ℕ, 0 < b ∧ x*b = a := by
  obtain ⟨q,rfl⟩ := hq
  have hd := q.den_pos
  have ht : 0 < (q.den:ℝ) := by exact_mod_cast hd
  have hh : (q:ℝ)*q.den = q.num := by rw [Rat.cast_def,div_mul_cancel₀ _ ht.ne']
  have hp : (0:ℝ) < q.num := hh ▸ mul_pos h ht
  have hi : (0:ℤ) < q.num := by exact_mod_cast hp
  exact ⟨q.num.toNat,q.den,hd,hh.trans (by exact_mod_cast (Int.toNat_of_nonneg hi.le).symm)⟩

structure Weights (T : Frozen k (Fin 2) γ δ) where
  q : ℕ
  cap : Fin 2 → ℕ
  pos : 0 < q
  clears : ∀ j, γ j*q = cap j
  divisible : ∀ c, T.m c ∣ q

theorem weights (T : Frozen k (Fin 2) γ δ) (h : ∀ i, 0 < γ i)
    (hr : ∀ i, ∃ q : ℚ, γ i = q) : Nonempty (Weights T) := by
  choose a b hb he using fun j => numerator (h j) (hr j)
  let q := (∏ j, b j) * ∏ c, T.m c
  have hq : 0 < q := Nat.mul_pos (Finset.prod_pos (fun j _ => hb j))
    (Finset.prod_pos (fun c _ => T.pos c))
  have hdiv (j) : b j ∣ q :=
    dvd_mul_of_dvd_left (dvd_prod_of_mem b (mem_univ j)) _
  refine ⟨⟨q,fun j => a j * (q / b j),hq,?_,fun c =>
    dvd_mul_of_dvd_right (dvd_prod_of_mem T.m (mem_univ c)) _⟩⟩
  intro j
  rw [Nat.cast_mul (a j),← he,mul_assoc,← Nat.cast_mul,mul_comm (b j),Nat.div_mul_cancel (hdiv j)]

abbrev Digits (T : Frozen k (Fin 2) γ δ) := Σ i, Fin (T.d i)
abbrev Indices (T : Frozen k (Fin 2) γ δ) := Digits T ⊕ (Σ c, Slot (T.m c))

namespace Weights

variable {T : Frozen k (Fin 2) γ δ} (W : Weights T)

def den (c : T.C) := W.q / T.m c

def weight (c : T.C) (a : Slot (T.m c)) := min (a.2.val * W.den c) (W.cap a.1)

def degree : Indices T → ℕ := Sum.elim (fun i => W.cap i.1) (fun u => W.weight u.1 u.2)

theorem slope (c : T.C) : W.den c * (1/(W.q:ℝ)) = 1/(T.m c:ℝ) := by
  have hp : 0 < (T.m c:ℝ) := Nat.cast_pos.mpr (T.pos c)
  have hq : 0 < (W.q:ℝ) := Nat.cast_pos.mpr W.pos
  rw [mul_one_div,div_eq_div_iff hq.ne' hp.ne',one_mul,← Nat.cast_mul]
  exact congrArg (fun a : ℕ => (a:ℝ)) (Nat.div_mul_cancel (W.divisible c))

theorem value (i : Fin 2) : W.cap i * (1/(W.q:ℝ)) = γ i := by
  rw [← W.clears i,mul_assoc,mul_one_div_cancel (by exact_mod_cast W.pos.ne'),mul_one]

theorem strict (c : T.C) (j : Fin 2) (a : ℕ) (h : (a:ℝ) < γ j * T.m c) :
    a*W.den c < W.cap j := by
  have hp : 0 < (T.m c:ℝ) := Nat.cast_pos.mpr (T.pos c)
  have h₁ : (↑(a*W.den c):ℝ) * (1/W.q) < W.cap j * (1/(W.q:ℝ)) := by
    rw [Nat.cast_mul,mul_assoc,W.slope,W.value,mul_one_div]
    exact (div_lt_iff₀ hp).mpr h
  exact_mod_cast (lt_of_mul_lt_mul_right h₁ (by positivity : 0 ≤ 1/(W.q:ℝ)))

end Weights

end BeyondBox.PlaneGlobal
