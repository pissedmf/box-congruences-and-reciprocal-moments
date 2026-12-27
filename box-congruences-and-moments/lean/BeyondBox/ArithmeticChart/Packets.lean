module

public import BeyondBox.ArithmeticChart.Prefix

/-!
# Open tests on a finite fibre after pseudo-division
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {σ F : Type*} [Field F] {m M d k o r t : ℕ}
  {x : Fin m → F} {z : F} {T : Finset (Form (Fin (m+1)))} {H : OneVar (Fin m)}

theorem pack_cost {T : Finset (Form σ)} (h : ∀ p ∈ T, Cost M t p) (u : Pack r T) :
    Cost M (t*r) (pack u) := by
  unfold pack
  refine (Cost.prod (d := t) _ _ ?_).mono (by rw [card_univ,Fintype.card_fin])
  intro i _
  cases u i with
  | none => exact Cost.one.mono (Nat.zero_le _)
  | some f => exact h f f.property

def packetCost (d t : ℕ) := t*d*d

def packet (H : OneVar (Fin m)) (d t : ℕ) (u : Pack r T) :=
  reduceBy H (dropFirst ((pack u)^r)) r (packetCost d t)

theorem packet_degree (h : ∀ p ∈ T, Cost M t p) (hr : r ≤ d) (u : Pack r T) :
    Cost M (packetCost d t) ((pack u)^r) :=
  ((pack_cost h u).pow r).mono (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) hr)

def testCost (d t : ℕ) :=
  packetCost d t + (growth d d d+1)*(packetCost d t)

theorem packet_short (h : ∀ p ∈ T, Cost M t p) (hr : r ≤ d)
    (hH : Short M (growth d d d) H) (u : Pack r T) : Short M (testCost d t) (packet H d t u) :=
  hH.reduce (packet_degree h hr u).dropped _ _

theorem packet_nonzero (d t : ℕ) (ht : passes (Fin.cons z x) T)
    (hl : evaluate x (H.coeff r) ≠ 0) (hz : (fibre x H).eval z = 0) (u : Pack r T) :
    fibre x (packet H d t u) ≠ 0 := by
  have hh : (fibre x H).coeff r ≠ 0 := by rw [fibre_coeff]; exact hl
  rw [packet,fibre_reduce]
  intro he
  have hq := (reduce_eval hz hh (fibre x (dropFirst ((pack u)^r))) (packetCost d t)).mp
    (by rw [he,eval_zero])
  rw [fibre_result,map_pow] at hq
  exact (pow_ne_zero _ (pack_nonzero ht u)) hq

theorem solve_tests [IsAlgClosed F] (h : ∀ p ∈ T, Cost M t p) (hr : 0 < r) (hd : r ≤ d)
    (hH : (fibre x H).natDegree = r) (hU : ∀ u : Pack r T, fibre x (packet H d t u) ≠ 0) :
    ∃ z : F, (fibre x H).eval z = 0 ∧ passes (Fin.cons z x) T := by
  apply common_root T (fun z => evaluate (Fin.cons z x)) hr hH
  intro u
  have he : fibre x (dropFirst ((pack u)^r)) = (fibre x (dropFirst (pack u)))^r := by
    rw [fibre,fibre,dropFirst,dropFirst,map_pow,Polynomial.map_pow]
  have hb := (packet_degree h hd u).fibre_degree x
  rw [he] at hb
  have hu := hU u
  rw [packet,fibre_reduce,he] at hu
  obtain ⟨z,hz,hn⟩ := exists_test_root hr hH hb hu
  rw [fibre_result] at hn
  exact ⟨z,hz,hn⟩

end BeyondBox.ArithmeticChart
