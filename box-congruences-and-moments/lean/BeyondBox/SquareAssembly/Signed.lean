module

public import BeyondBox.CubicFourier.Main

/-!
# Exact inversion using a single centred representative in each residue class
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAssembly

open CubicFourier

namespace Spectrum

variable {N : ℕ} [NeZero N]

theorem inversion (w : ZMod N → ℂ) (z : ZMod N) :
    ∑ k, transform w (-k) * ZMod.stdAddChar (z * k) = (N : ℂ) * w z := by
  unfold transform
  simp_rw [sum_mul]
  rw [sum_comm]
  have e (y k : ZMod N) :
      w y * ZMod.stdAddChar (y * -k) * ZMod.stdAddChar (z * k) =
      w y * ZMod.stdAddChar (k * (z - y)) := by
    rw [mul_assoc,← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [e,← mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
  simp [ZMod.card,sub_eq_zero,mul_ite,mul_comm]

structure Index (N : ℕ) where
  sign : ZMod N → Bool
  len : ZMod N → ℕ
  bound : ∀ k, 2 * len k ≤ N
  value : ∀ k, k = if sign k then (len k : ZMod N) else -(len k : ZMod N)

def indices (N : ℕ) [NeZero N] : Index N := by
  choose s n hn he using (signed_index (N := N))
  exact ⟨s,n,hn,he⟩

namespace Index

variable (A : Index N) {k : ZMod N} {s : Bool} {n : ℕ}

omit [NeZero N] in
theorem positive (hk : k ≠ 0) : 0 < A.len k := by
  by_contra! h
  exact hk (by simpa [Nat.eq_zero_of_le_zero h] using A.value k)

omit [NeZero N] in
theorem repr (hk : k ≠ 0) (hs : A.sign k = s) (hn : A.len k - 1 = n) :
    (signed s n : ZMod N) = k := by
  have hp := A.positive hk
  have h : A.len k = n + 1 := by omega
  have he := A.value k
  rw [h,hs] at he
  cases s <;> simpa [signed] using he.symm

def coeff (v : ZMod N → ℂ) (s : Bool) (n : ℕ) :=
  ∑ k, if (k ≠ 0 ∧ A.sign k = s) ∧ A.len k - 1 = n then v k else 0

theorem coeff_cases (v : ZMod N → ℂ) (s : Bool) (n : ℕ) :
    A.coeff v s n = 0 ∨ ∃ k, A.len k = n + 1 ∧ A.coeff v s n = v k := by
  by_cases h : ∃ k, (k ≠ 0 ∧ A.sign k = s) ∧ A.len k - 1 = n
  · obtain ⟨k,hk⟩ := h
    have hp := A.positive hk.1.1
    have hh := hk.2
    refine .inr ⟨k,by omega,?_⟩
    unfold coeff
    rw [sum_eq_single_of_mem k (mem_univ _),ite_eq_left hk]
    intro j _ hj
    refine ite_eq_right (fun h => hj ?_)
    exact (A.repr h.1.1 h.1.2 h.2).symm.trans (A.repr hk.1.1 hk.1.2 hk.2)
  · exact .inl (sum_eq_zero fun k _ => ite_eq_right fun hk => h ⟨k,hk⟩)

theorem mode (v : ZMod N → ℂ) (s : Bool) (z : ZMod N) {K : ℕ} (hK : N ≤ K) :
    (∑ n ∈ range K, A.coeff v s n * wave N (signed s n) z) =
      ∑ k, if k ≠ 0 ∧ A.sign k = s then v k * ZMod.stdAddChar (z * k) else 0 := by
  unfold coeff
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : k ≠ 0 ∧ A.sign k = s
  · have hmem : A.len k - 1 ∈ range K := by
      rw [mem_range]
      have := A.positive h.1
      have := A.bound k
      omega
    rw [ite_eq_left h,sum_eq_single_of_mem _ hmem,ite_eq_left ⟨h,rfl⟩,wave,A.repr h.1 h.2 rfl]
    intro j _ hj
    rw [ite_eq_right (fun hj' => hj hj'.2.symm),zero_mul]
  · simp [h]

theorem regroup (v : ZMod N → ℂ) (z : ZMod N) {K : ℕ} (hK : N ≤ K) :
    v 0 * wave N 0 z +
      ((∑ n ∈ range K, A.coeff v true n * wave N (signed true n) z) +
       ∑ n ∈ range K, A.coeff v false n * wave N (signed false n) z) =
      ∑ k, v k * ZMod.stdAddChar (z * k) := by
  have hzero : v 0 * wave N 0 z =
      ∑ k : ZMod N, if k = 0 then v k * ZMod.stdAddChar (z * k) else 0 := by simp [wave]
  rw [hzero,A.mode v true z hK,A.mode v false z hK,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k = 0
  · simp [hk]
  · cases A.sign k <;> simp [hk]

end Index
end Spectrum

end BeyondBox.SquareAssembly
