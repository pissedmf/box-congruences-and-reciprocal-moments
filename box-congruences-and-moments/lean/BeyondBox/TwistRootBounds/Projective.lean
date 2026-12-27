module

public import BeyondBox.TwistRootBounds.Base

/-!
# Projective root labels at a prime power
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistRootBounds

open BeyondBox.TwistFrames

variable {A B : ℤ} {p k : ℕ}

theorem unitary_prime_power (hp : p.Prime) {d : ℕ} (hd : d ∣ p ^ k)
    (hc : d.Coprime (p ^ k / d)) : d = 1 ∨ d = p ^ k := by
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  by_cases he : i = 0
  · exact Or.inl (by rw [he, pow_zero])
  by_cases hk : i = k
  · exact Or.inr (by rw [hk])
  have hpow : p ^ k / p ^ i = p ^ (k - i) := by
    have he' : p ^ k = p ^ i * p ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hi]
    rw [he', Nat.mul_div_cancel_left _ (pow_pos hp.pos i)]
  rw [hpow] at hc
  have hc' : p.Coprime p := Nat.Coprime.of_dvd (dvd_pow_self _ he)
    (dvd_pow_self _ (by omega : k - i ≠ 0)) hc
  exact (hp.ne_one (by simpa [Nat.Coprime] using hc')).elim

theorem prime_power_set (A B : ℤ) (hp : p.Prime) (_hk : 0 < k) :
    rootSet A B (p ^ k) =
      insert (p ^ k, 0) ((roots A B ((p ^ k) ^ 2)).image fun x => (1, x)) := by
  have ht : 0 < p ^ k := pow_pos hp.pos _
  ext ⟨d, x⟩
  rw [root_mem, mem_insert, mem_image]
  constructor
  · rintro ⟨_, hd, hc, hx, hf⟩
    change d ∣ p ^ k at hd
    rcases unitary_prime_power hp hd hc with rfl | rfl
    · exact Or.inr ⟨x, roots_mem.mpr ⟨by simpa using hx, by simpa [f] using hf⟩, rfl⟩
    · have he : x = 0 := by simpa [Nat.div_self ht] using hx
      exact Or.inl (by rw [he])
  · rintro (h | ⟨t, h, he⟩)
    · cases h
      simp [IsRoot, ht, Nat.div_self ht]
    · cases he
      obtain ⟨hl, hf⟩ := roots_mem.mp h
      simpa [IsRoot, ht, hl, f] using hf

theorem projective_card (A B : ℤ) (hp : p.Prime) (hk : 0 < k) :
    (rootSet A B (p ^ k)).card = 1 + (roots A B ((p ^ k) ^ 2)).card := by
  have hu : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk.ne'
  rw [prime_power_set A B hp hk, card_insert_of_notMem, card_image_of_injective, add_comm]
  · exact fun _ _ h => congrArg Prod.snd h
  · intro h
    obtain ⟨_, _, he⟩ := mem_image.mp h
    exact hu.ne (congrArg Prod.fst he)

/-- The strict inequality for the first local factor includes bad primes. -/
theorem base_lt (hp : p.Prime) : (rootSet A B p).card < p * (p + 1) := by
  have h := projective_card A B hp (show 0 < (1 : ℕ) by decide)
  rw [pow_one] at h
  have hc : (roots A B (p ^ 2)).card ≤ p ^ 2 :=
    (card_filter_le _ _).trans_eq (card_range _)
  rw [h, mul_add, mul_one, ← pow_two]
  have hp' := hp.one_lt
  omega

theorem roots_step (A B : ℤ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (roots A B (m * n)).card ≤ n * (roots A B m).card := by
  have hcard : n * (roots A B m).card = ((range n) ×ˢ roots A B m).card := by simp
  rw [hcard]
  apply card_le_card_of_injOn (fun x => (x / m, x % m))
  · intro x hx
    refine mem_product.mpr ⟨mem_range.mpr ?_, reduce hm (dvd_mul_right _ _) hx⟩
    rw [Nat.div_lt_iff_lt_mul hm, mul_comm]
    exact (roots_mem.mp hx).1
  · intro x hx y hy he
    obtain ⟨hd, hr⟩ := Prod.mk.inj he
    exact (Nat.mod_add_div x m).symm.trans (by rw [hd, hr, Nat.mod_add_div])

theorem bad_nonneg {h : ℕ} (hp : p.Prime) (hh : 0 < h) :
    (rootSet A B (p ^ (h + 1))).card ≤ p ^ 2 * (rootSet A B (p ^ h)).card := by
  rw [projective_card A B hp hh, projective_card A B hp (Nat.succ_pos h), pow_succ p h,
    mul_pow, mul_add, mul_one]
  exact add_le_add (one_le_pow₀ hp.one_lt.le)
    (roots_step A B (pow_pos (pow_pos hp.pos h) 2) (p ^ 2))

end BeyondBox.TwistRootBounds
