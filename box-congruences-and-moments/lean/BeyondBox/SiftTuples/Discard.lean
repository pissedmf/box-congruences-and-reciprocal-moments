module

public import BeyondBox.SiftTuples.Cutoff
public import BeyondBox.SiftTuples.Box
public import BeyondBox.SiftTuples.Model

/-!
# The local valuation columns recover the integer Euler factors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

variable {ι : Type*} [Fintype ι] {P : ι → Finset ℕ} {U : Finset ℕ} {w C : ℕ}

omit [Fintype ι] in
theorem prime_avoids_product {p : ℕ} (hp : p.Prime) (x : ι → ℕ) (S : Finset ι) :
    (¬p ∣ ∏ i ∈ S, x i) ↔ ∀ i ∈ S, ¬p ∣ x i := by
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert i S hi ih =>
    rw [prod_insert hi, hp.dvd_mul, not_or, ih, forall_mem_insert]

theorem record_unit_iff (h : ∀ i, U ⊆ P i) (p : U) (hp : Nat.Prime p.val)
    {x : ι → ℕ} (hx : ∀ i, 0 < x i) (hc : ∀ i, x i ≤ C) :
    (separate h C (record P C x)).1.1 p = 0 ↔ ¬p.val ∣ ∏ i, x i := by
  rw [funext_iff, prime_avoids_product hp]
  simp only [mem_univ, forall_true_left, Pi.zero_apply]
  refine forall_congr' fun i => ?_
  rw [Fin.ext_iff, Fin.val_zero, hp.dvd_iff_one_le_factorization (hx i).ne']
  have hm := (Nat.factorization_lt p.val (hx i).ne').le.trans (hc i)
  change min ((x i).factorization p.val) C = 0 ↔ _
  rw [min_eq_left hm]
  omega

omit [Fintype ι] in
theorem local_actual {q p : ℕ} {s : ℤ} (hq : q.Coprime s.natAbs) (hp : Nat.Prime p)
    (N : ℕ) (y : ι → Fin (C+1)) (hy : y = 0 ↔ ¬p ∣ N) :
    localWeight (kind q s p) p y = weightFactor (q*N) s p := by
  by_cases hd : p ∣ q
  · have hn : ¬(p:ℤ) ∣ s := by
      intro h
      have hps : p ∣ s.natAbs := by
        obtain ⟨k,hk⟩ := h
        exact ⟨k.natAbs, by rw [hk, Int.natAbs_mul, Int.natAbs_natCast]⟩
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,hps⟩ hq
    simp [kind, hd, localWeight, weightFactor, hp, hn, hp.dvd_mul]
  by_cases hs : (p:ℤ) ∣ s <;> by_cases hN : p ∣ N <;>
    simp [kind, hd, hs, localWeight, weightFactor, hp, hp.dvd_mul, hy, hN]

theorem weight_prefix (hp : ∀ p ∈ U, Nat.Prime p) (hU : initial w ⊆ U)
    {q : ℕ} {s : ℤ} (hq : q.Coprime s.natAbs) (h : ∀ i, U ⊆ P i)
    {x : ι → ℕ} (hx : ∀ i, 0 < x i) (hc : ∀ i, x i ≤ C) :
    partialWeight (localKinds U q s) (cutoff w) (separate h C (record P C x)).1 =
      ∏ p ∈ range (w+1), weightFactor (q * ∏ i, x i) s p := by
  rw [← prefix_filter (f := weightFactor _ s) (fun p h => by simp [weightFactor,h]),
    ← cutoff_product hp hU]
  refine prod_congr rfl fun p _ => ?_
  split
  · exact local_actual hq (hp p p.property) _ _ (record_unit_iff h p (hp p p.property) hx hc)
  · exact rfl

theorem weight_error (hp : ∀ p ∈ U, Nat.Prime p) (hU : initial w ⊆ U)
    {q r : ℕ} {s : ℤ} (hq : q.Coprime s.natAbs) (h : ∀ i, U ⊆ P i)
    {x : ι → ℕ} (hx : ∀ i, 0 < x i) (hc : ∀ i, x i ≤ C)
    (hw : 0 < w) (hs : s ≠ 0) (hsw : s.natAbs ≤ w) (hq₀ : 0 < q)
    (hr : q * (∏ i, x i) < 2 ^ r) (he : eulerError w r 4 ≤ 1/2) :
    |model (q * ∏ i, x i) s - partialWeight (localKinds U q s) (cutoff w)
      (separate h C (record P C x)).1| ≤ 2 * eulerError w r 4 * mertensProduct w := by
  have hN := Nat.mul_pos hq₀ (prod_pos (s := univ) (f := x) fun i _ => hx i)
  have ht := (weight_tail hw hs hsw hN hr).error he
  rw [← weight_prefix hp hU hq h hx hc] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (partialWeight_bound hp hU _ _)
    (by unfold eulerError; positivity))

end BeyondBox.SiftTuples

/-!
# Uniform costs of discarding the high-prime tilts
-/

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

variable {ι : Type*} [Fintype ι] {P : ι → Finset ℕ} {U : Finset ℕ} {w C : ℕ}

theorem cutoff_tilt (U : Finset ℕ) (n : ℕ) (hw : 0 < w) :
    tiltCost (U := U) (cutoff w) n ≤ 8 * (n:ℝ) / w := by
  have he : tiltCost (U := U) (cutoff w) n =
      8 * (n:ℝ) * ∑ p ∈ U, if w < p then 1 / (p:ℝ)^2 else 0 := by
    rw [mul_sum, ← sum_attach U]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : w < p.val
    · simp [cutoff, h, h.not_ge, div_eq_mul_inv]
    · simp [cutoff, h, le_of_not_gt h]
  rw [he]
  exact (mul_le_mul_of_nonneg_left (square_tail_filter U hw)
    (by positivity : 0 ≤ 8 * (n:ℝ))).trans_eq (by rw [mul_one_div])

theorem shift_kept (q : ℕ) {s : ℤ} (hs : s ≠ 0) (hsw : s.natAbs ≤ w) :
    ∀ p : U, localKinds U q s p = .shift → cutoff w p := by
  intro p hp
  by_contra h
  have hn : ¬(p.val:ℤ) ∣ s := shift_avoided hs hsw (lt_of_not_ge h)
  by_cases hd : p.val ∣ q <;> simp [localKinds, kind, hd, hn] at hp

theorem box_card {a b : ι → ℕ} (hab : ∀ i, a i ≤ b i) :
    ((box a b).card : ℝ) = volume a b := by
  rw [box, Fintype.card_piFinset, Nat.cast_prod]
  exact prod_congr rfl fun i _ => by rw [Nat.card_Ioc, Nat.cast_sub (hab i)]

def modelOnBox (q : ℕ) (s : ℤ) (x : ι → ℕ) := model (q * ∏ i, x i) s

theorem box_weight_error (hp : ∀ p ∈ U, Nat.Prime p) (hU : initial w ⊆ U)
    {q r : ℕ} {s : ℤ} (hq : q.Coprime s.natAbs) (h : ∀ i, U ⊆ P i)
    {a b : ι → ℕ} (hab : ∀ i, a i ≤ b i) (hc : ∀ i, b i ≤ C)
    (hw : 0 < w) (hs : s ≠ 0) (hsw : s.natAbs ≤ w) (hq₀ : 0 < q)
    (hr : q * (∏ i, b i) < 2 ^ r) (he : eulerError w r 4 ≤ 1/2) :
    (∑ x ∈ box a b, |modelOnBox q s x -
      modelWeight h (localKinds U q s) (cutoff w) (record P C x)|) ≤
      volume a b * (2 * eulerError w r 4 * mertensProduct w) := by
  rw [← box_card hab, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => ?_
  have hm (i : ι) : a i < x i ∧ x i ≤ b i := mem_Ioc.mp (Fintype.mem_piFinset.mp hx i)
  have hr' : q * (∏ i, x i) < 2 ^ r := lt_of_le_of_lt (Nat.mul_le_mul_left _
    (prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => (hm i).2))) hr
  exact weight_error hp hU hq h (fun i => lt_of_le_of_lt (Nat.zero_le _) (hm i).1)
    (fun i => (hm i).2.trans (hc i)) hw hs hsw hq₀ hr' he

end BeyondBox.SiftTuples
