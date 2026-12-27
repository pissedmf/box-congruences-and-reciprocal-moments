module

public import BeyondBox.MultiplierMoment.Clock
public import BeyondBox.MultiplierMoment.Variation

/-!
# Finite Fourier energy on a uniform mesh
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment


open BeyondBox.Pairs.Targets
open scoped ComplexConjugate

variable {U : ℕ} [NeZero U] {s : Finset ℕ}

def tone (U : ℕ) [NeZero U] (k n : ℕ) := char ((k : ZMod U) * (n : ZMod U))

@[simp] theorem tone_norm (U : ℕ) [NeZero U] (k n : ℕ) : ‖tone U k n‖ = 1 := unit _

theorem tone_succ (U : ℕ) [NeZero U] (k n : ℕ) :
    tone U k (n+1) = tone U k n * char (k : ZMod U) := by
  rw [tone, tone, Nat.cast_add, Nat.cast_one, mul_add, mul_one, addition]

theorem tone_neg (U : ℕ) [NeZero U] (k n : ℕ) :
    conj (tone U k n) = char (-((k : ZMod U) * (n : ZMod U))) := by
  have he : tone U k n ≠ 0 := by
    intro h
    have hh := tone_norm U k n
    rw [h, norm_zero] at hh
    exact zero_ne_one hh
  apply mul_left_cancel₀ he
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, tone_norm]
  rw [tone, ← addition, add_neg_cancel]
  simp

theorem tone_inner {k l : ℕ} (hk : k ∈ range U) (hl : l ∈ range U) :
    ∑ n ∈ range U, tone U k n * conj (tone U l n) = if k = l then (U : ℂ) else 0 := by
  simp only [tone_neg]
  simp only [tone, ← addition, ← sub_eq_add_neg, ← sub_mul, ortho]
  have he : (k : ZMod U) - (l : ZMod U) = 0 ↔ k = l := by
    rw [sub_eq_zero]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hk), ZMod.val_natCast_of_lt (mem_range.mp hl)]
      using congrArg ZMod.val h
  simp only [he]

def poly (U : ℕ) [NeZero U] (s : Finset ℕ) (v : ℕ → ℂ) (n : ℕ) :=
  ∑ k ∈ s, tone U k n * v k

theorem poly_energy (hs : s ⊆ range U) (v : ℕ → ℂ) :
    (∑ n ∈ range U, ‖poly U s v n‖ ^ 2) = U * ∑ k ∈ s, ‖v k‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have he (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have expand (n : ℕ) :
      poly U s v n * conj (poly U s v n) =
        ∑ k ∈ s, ∑ l ∈ s, tone U k n * conj (tone U l n) * (v k * conj (v l)) := by
    rw [poly, map_sum, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by rw [map_mul]; ring
  simp only [he, expand]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm, sum_eq_single_of_mem k hk]
  · rw [← sum_mul, tone_inner (hs hk) (hs hk), ite_eq_left rfl]
  intro l hl h
  rw [← sum_mul, tone_inner (hs hk) (hs hl), ite_eq_right (Ne.symm h), zero_mul]

theorem shifted_sum {G : Type*} [AddCommMonoid G] (U : ℕ) (g : ℕ → G) :
    (∑ z ∈ initial U, g (z.toNat - 1)) = ∑ n ∈ range U, g n := by
  symm
  refine sum_bij (fun n _ => (n : ℤ) + 1) ?_ ?_ ?_ ?_
  · intro n hn
    have := mem_range.mp hn
    exact mem_initial.mpr (by omega)
  · intro n _ m _ h; omega
  · intro z hz
    have := mem_initial.mp hz
    exact ⟨z.toNat - 1, mem_range.mpr (by omega), by omega⟩
  intro n _
  rw [show ((n : ℤ) + 1).toNat - 1 = n by omega]

def step (U : ℕ) [NeZero U] (v : ℕ → ℂ) (k : ℕ) := (char (k : ZMod U) - 1) * v k

theorem poly_succ (U : ℕ) [NeZero U] (s : Finset ℕ) (v : ℕ → ℂ) (n : ℕ) :
    poly U s v (n+1) = poly U s (fun k => char (k : ZMod U) * v k) n := by
  simp only [poly, tone_succ, mul_assoc]

theorem delta_poly (U : ℕ) [NeZero U] (s : Finset ℕ) (v : ℕ → ℂ)
    {z : ℤ} (hz : z ∈ initial U) :
    delta (poly U s v) z = poly U s (step U v) (z.toNat - 1) := by
  have := mem_initial.mp hz
  have he := poly_succ U s v (z.toNat - 1)
  rw [show z.toNat - 1 + 1 = z.toNat by omega] at he
  rw [delta, he, poly, poly, poly, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by unfold step; ring

theorem amplitude_energy (hs : s ⊆ range U) (v : ℕ → ℂ) :
    ∑ z ∈ initial U, amplitude (poly U s v) z ^ 2 ≤ 4 * (U : ℝ) * ∑ k ∈ s, ‖v k‖ ^ 2 := by
  let w (k : ℕ) := char (k : ZMod U) * v k
  have hh (z : ℤ) (hz : z ∈ initial U) : amplitude (poly U s v) z ^ 2 ≤
      2 * ‖poly U s w (z.toNat - 1)‖ ^ 2 + 2 * ‖poly U s v (z.toNat - 1)‖ ^ 2 := by
    have := mem_initial.mp hz
    have he := poly_succ U s v (z.toNat - 1)
    rw [show z.toNat - 1 + 1 = z.toNat by omega] at he
    rw [amplitude, he]
    change (‖poly U s w (z.toNat - 1)‖ + ‖poly U s v (z.toNat - 1)‖)^2 ≤ _
    nlinarith [sq_nonneg (‖poly U s w (z.toNat - 1)‖ - ‖poly U s v (z.toNat - 1)‖)]
  refine (sum_le_sum hh).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum,
    shifted_sum U (fun n => ‖poly U s w n‖ ^ 2), shifted_sum U (fun n => ‖poly U s v n‖ ^ 2),
    poly_energy hs, poly_energy hs]
  simp only [w, norm_mul, unit, one_mul]
  ring

theorem delta_energy (hs : s ⊆ range U) (v : ℕ → ℂ) :
    ∑ z ∈ initial U, ‖delta (poly U s v) z‖ ^ 2 = U * ∑ k ∈ s, ‖step U v k‖ ^ 2 := by
  rw [sum_congr rfl (fun z hz => congrArg (fun x : ℂ => ‖x‖ ^ 2) (delta_poly U s v hz)),
    shifted_sum U (fun n => ‖poly U s (step U v) n‖ ^ 2), poly_energy hs]

end BeyondBox.MultiplierMoment
