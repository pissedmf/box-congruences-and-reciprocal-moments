module

public import BeyondBox.SquareTail.Conditions

/-!
# Local loss at prescribed primes and singular reductions
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareTail

/-- Local readings of the resolution of the single-slot boundary.
The components are indexed by E, with pullback multiplicity m,
one plus the Jacobian order A, and contact l. -/
structure Contact (x : ℤ × ℤ × ℤ) (p : ℕ) where
  E : Finset ℕ
  m : ℕ → ℕ
  A : ℕ → ℕ
  l : ℕ → ℕ
  order : ∑ e ∈ E, m e * l e = mult (boundary x) p
  positive : ∀ e ∈ E, 1 ≤ A e
  strict : ∀ e ∈ E, A e = 1 → m e = 1
  ideal : ℕ → ℕ
  noDivisor : ∀ e ∈ E, A e = 1 → ideal e = 0
  principal : singular x p → 0 < ∑ e ∈ E, ideal e * l e
  smooth : (p : ℤ) ∣ value x → ¬ (p : ℤ) ∣ index x →
    ∀ e ∈ E, 0 < l e → m e = 1

variable {x : ℤ × ℤ × ℤ} {p q r : ℕ}

namespace Contact

variable (c : Contact x p)

def weight := ∑ e ∈ c.E, c.A e * c.l e

theorem compare (h : ∀ e ∈ c.E, 0 < c.l e → c.m e = 1) :
    mult (boundary x) p ≤ c.weight := by
  rw [← c.order]
  refine sum_le_sum fun e he => ?_
  by_cases hl : 0 < c.l e
  · exact Nat.mul_le_mul_right _ ((h e he hl).le.trans (c.positive e he))
  · simp [Nat.eq_zero_of_not_pos hl]

/-- The product of the two centre ideals has order zero along
strict transforms. Positive order forces an exceptional contact. -/
theorem centre (h : singular x p) : ∃ e ∈ c.E, 2 ≤ c.A e ∧ 0 < c.l e := by
  by_contra hn
  apply (c.principal h).ne'
  refine sum_eq_zero fun e he => ?_
  by_cases hl : 0 < c.l e
  · have hne : ¬ 2 ≤ c.A e := fun h' => hn ⟨e,he,h',hl⟩
    have hA := c.positive e he
    rw [c.noDivisor e he (by omega), zero_mul]
  · rw [Nat.eq_zero_of_not_pos hl, mul_zero]

theorem exceptional (h : ∃ e ∈ c.E, 2 ≤ c.A e ∧ 0 < c.l e) : 2 ≤ c.weight := by
  obtain ⟨e,he,hA,hl⟩ := h
  refine le_trans ?_ (single_le_sum (f := fun e => c.A e * c.l e)
    (fun _ _ => Nat.zero_le _) he)
  exact hA.trans (Nat.le_mul_of_pos_right _ hl)

theorem alternatives : 2 ≤ c.weight ∨ mult (boundary x) p ≤ c.weight := by
  by_cases h : ∃ e ∈ c.E, 2 ≤ c.A e ∧ 0 < c.l e
  · exact Or.inl (c.exceptional h)
  right
  refine c.compare fun e he hl => c.strict e he ?_
  have hA := c.positive e he
  have hn : ¬ 2 ≤ c.A e := fun h₂ => h ⟨e,he,h₂,hl⟩
  omega

theorem at_least_one (hp : p ∈ places (boundary x)) : 1 ≤ c.weight :=
  c.alternatives.elim (fun h => (by decide : 1 ≤ 2).trans h)
    (fun h => (one_le_mult hp).trans h)

theorem square (hz : boundary x ≠ 0) (hp : p.Prime) (hs : (p : ℤ)^2 ∣ boundary x) :
    2 ≤ c.weight :=
  c.alternatives.elim id (fun h => (mult_ge hz hp hs).trans h)

end Contact

theorem Imposed.square (h : Imposed x q) (hp : p ∣ q) : (p : ℤ)^2 ∣ value x :=
  (pow_dvd_pow_of_dvd (by exact_mod_cast hp : (p : ℤ) ∣ (q : ℤ)) 2).trans h.divides

theorem Imposed.primes (h : Imposed x q) : q.primeFactors ⊆ places (boundary x) := by
  intro p hp
  refine mem_places h.nonzero (Nat.prime_of_mem_primeFactors hp) (dvd_mul_of_dvd_right ?_ _)
  exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (h.square (Nat.dvd_of_mem_primeFactors hp))

theorem extra_mem (hz : boundary x ≠ 0) (hp : p.Prime) (he : extra p q x) :
    p ∈ places (boundary x) := by
  refine mem_places hz hp ?_
  rcases he with ⟨_,h⟩ | ⟨_,h|h⟩ | ⟨h,_⟩ | ⟨h,_⟩
  · exact dvd_mul_of_dvd_right ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans h) _
  · exact dvd_mul_of_dvd_right ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h) _
  · exact dvd_mul_of_dvd_left ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h) _
  · exact dvd_mul_of_dvd_right h _
  · exact dvd_mul_of_dvd_left h _

theorem extra_cube (h : Imposed x q) (hp : p.Prime) (hd : p ∣ q) (he : extra p q x) :
    (p : ℤ)^3 ∣ value x := by
  rcases he with ⟨_,h₃⟩ | ⟨h',_⟩ | ⟨_,h'⟩ | ⟨h',_⟩
  · exact h₃
  · exact (h' hd).elim
  · exact (h.unit _ hp hd h').elim
  · exact (h.unit _ hp hd (dvd_mul_of_dvd_left h' _)).elim

theorem extra_weight (h : Imposed x q) (hp : p.Prime) (c : Contact x p)
    (he : extra p q x) : 2 ≤ c.weight := by
  rcases he with ⟨hd,_⟩ | ⟨_,h₂|h₂⟩ | hs
  · exact c.square h.nonzero hp (dvd_mul_of_dvd_right (h.square hd) _)
  · exact c.square h.nonzero hp (dvd_mul_of_dvd_right h₂ _)
  · exact c.square h.nonzero hp (dvd_mul_of_dvd_left h₂ _)
  · exact c.exceptional (c.centre hs)

/-- The base loss and the new loss both count even at the same prime. -/
theorem local_weight (h : Imposed x q) (hp : p ∈ places (boundary x))
    (hr : extra r q x) (c : Contact x p) :
    1 + (if p ∈ q.primeFactors then 1 else 0) + (if p = r then 1 else 0) ≤ c.weight := by
  have pp := prime_mem hp
  by_cases hq : p ∈ q.primeFactors
  · have hd := Nat.dvd_of_mem_primeFactors hq
    rw [ite_eq_left hq]
    by_cases he : p = r
    · subst r
      rw [ite_eq_left rfl]
      have h₃ := extra_cube h pp hd hr
      have h₁ := (dvd_pow_self _ (by decide : 3 ≠ 0)).trans h₃
      exact (mult_ge (n := 3) h.nonzero pp (dvd_mul_of_dvd_right h₃ _)).trans
        (c.compare (c.smooth h₁ (h.unit _ pp hd)))
    · rw [ite_eq_right he]
      exact c.square h.nonzero pp (dvd_mul_of_dvd_right (h.square hd) _)
  · rw [ite_eq_right hq]
    by_cases he : p = r
    · subst r
      rw [ite_eq_left rfl]
      exact extra_weight h pp c hr
    · rw [ite_eq_right he]
      exact c.at_least_one hp

open Real

def count (x : ℤ × ℤ × ℤ) := ∑ p ∈ places (boundary x), log p

def correction (x : ℤ × ℤ × ℤ) (w : ℕ → ℕ) :=
  ∑ p ∈ places (boundary x), ((w p : ℝ) - mult (boundary x) p) * log p

def Reads (x : ℤ × ℤ × ℤ) (w : ℕ → ℕ) :=
  ∀ p ∈ places (boundary x), ∃ c : Contact x p, w p = c.weight

variable {w : ℕ → ℕ}

theorem total_weight (h : Imposed x q) (hr : r.Prime) (he : extra r q x)
    (hw : Reads x w) :
    count x + log q + log r ≤ ∑ p ∈ places (boundary x), (w p : ℝ) * log p := by
  let S := places (boundary x)
  have hsub : S.filter (fun p => p ∈ q.primeFactors) = q.primeFactors := by
    ext p
    exact mem_filter.trans (and_iff_right_of_imp fun hp => h.primes hp)
  have hq : log q = ∑ p ∈ S, if p ∈ q.primeFactors then log p else 0 := by
    rw [← sum_filter, hsub, squarefree_log h.squarefree]
  have hℓ : log r = ∑ p ∈ S, if p = r then log p else 0 := by
    rw [sum_ite_eq',ite_eq_left (extra_mem h.nonzero hr he)]
  unfold count
  rw [hq, hℓ, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨c,hc⟩ := hw _ hp
  rw [hc]
  have h' := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (local_weight h hp he c)) (nonneg_log (prime_mem hp))
  simpa only [Nat.cast_add, apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_one, Nat.cast_zero, add_mul,
    ite_mul, one_mul, zero_mul] using h'

theorem allowance_exact (h : Imposed x q) (hr : r.Prime) (he : extra r q x)
    (hw : Reads x w) :
    count x - correction x w ≤ log (boundary x).natAbs - log q - log r := by
  have ht := total_weight h hr he hw
  unfold correction
  simp_rw [sub_mul]
  rw [sum_sub_distrib, log_value h.nonzero]
  linarith

theorem allowance {H κ δ σ C : ℝ} (hH : 0 < H) (hC : 0 < C)
    (h : Conditions H κ δ σ C q x) (hw : Reads x w) :
    count x - (5 * log H + correction x w) ≤
      (5 - κ - δ) * log H + 2 * log C := by
  obtain ⟨r,hr,hR,he⟩ := h.exception
  have h₁ := log_le_log (Nat.cast_pos.mpr (Int.natAbs_pos.mpr h.nonzero)) h.size
  have h₂ := log_le_log (by positivity : 0 < H ^ κ / C) h.lower
  have h₃ := log_le_log (by positivity : 0 < H ^ δ) hR.le
  rw [log_mul hC.ne' (by positivity), log_pow] at h₁
  rw [log_div (by positivity) hC.ne', log_rpow hH] at h₂
  rw [log_rpow hH] at h₃
  push_cast at h₁
  linarith only [allowance_exact h.toImposed hr he hw, h₁, h₂, h₃]

end BeyondBox.SquareTail
