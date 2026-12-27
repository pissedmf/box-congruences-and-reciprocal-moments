module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A partition of the cyclotomic degrees differing by one
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

/-- The negative signs, specified by the exact sum of their degrees. -/
def Balanced (h : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ h.divisors ∧ 2 * s.sum Nat.totient + 1 = h

private theorem phi105 : Nat.totient 105 = 48 := by
  rw [show 105 = 3*(5*7) from rfl,
    Nat.totient_mul (by decide : Nat.Coprime 3 (5*7)),
    Nat.totient_mul (by decide : Nat.Coprime 5 7),
    Nat.totient_prime (by decide : Nat.Prime 3),
    Nat.totient_prime (by decide : Nat.Prime 5),
    Nat.totient_prime (by decide : Nat.Prime 7)]

private theorem phi5 : Nat.totient 5 = 4 := Nat.totient_prime (by decide : Nat.Prime 5)

/-- Negative signs at successive odd and even 11-adic valuations, before dilation. -/
private def block : Finset ℕ := {55,77,1155,605,12705}

private theorem block_sum : block.sum Nat.totient = 6300 := by
  have hp : Nat.Prime 11 := by decide
  have h55 : Nat.totient 55 = 40 := by
    rw [show 55=11*5 from rfl,Nat.totient_mul_of_prime_of_not_dvd hp (by decide),phi5]
  have h77 : Nat.totient 77 = 60 := by
    rw [show 77=11*7 from rfl,Nat.totient_mul_of_prime_of_not_dvd hp (by decide),
      Nat.totient_prime (by decide : Nat.Prime 7)]
  have h1155 : Nat.totient 1155 = 480 := by
    rw [show 1155=11*105 from rfl,Nat.totient_mul_of_prime_of_not_dvd hp (by decide),phi105]
  have h605 : Nat.totient 605 = 440 := by
    rw [show 605=11*55 from rfl,Nat.totient_mul_of_dvd (by decide : 11 ∣ (55:ℕ)),h55]
  have h12705 : Nat.totient 12705 = 5280 := by
    rw [show 12705=11*1155 from rfl,Nat.totient_mul_of_dvd (by decide : 11 ∣ (1155:ℕ)),h1155]
  norm_num [block,h55,h77,h1155,h605,h12705]

private theorem phi_lift {m : ℕ} (hm : 11 ∣ m) (i : ℕ) :
    Nat.totient (m * 11^i) = Nat.totient m * 11^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,← mul_assoc, mul_comm _ 11,
      Nat.totient_mul_of_dvd (dvd_mul_of_dvd_left hm _),ih]
    ring

private theorem lift_block (i : ℕ) :
    ∃ t : Finset ℕ, (∀ m ∈ t, m ∣ 12705 * 11^i ∧ ¬ m ∣ 105 * 11^i) ∧
      t.sum Nat.totient = 6300 * 11^i := by
  have hblock : ∀ m ∈ block, m ∣ 12705 ∧ ¬ m ∣ 105 ∧ 11 ∣ m := by
    unfold block
    decide
  have hpos : 0 < (11:ℕ)^i := by positivity
  refine ⟨block.image (· * 11^i), ?_, ?_⟩
  · intro m hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    exact ⟨mul_dvd_mul (hblock k hk).1 (dvd_refl _),
      fun h => (hblock k hk).2.1 (Nat.dvd_of_mul_dvd_mul_right hpos h)⟩
  · rw [sum_image (by
        intro m _ n _ h
        exact Nat.eq_of_mul_eq_mul_right hpos h),
      ← block_sum, Finset.sum_mul]
    exact sum_congr rfl fun m hm => phi_lift (hblock m hm).2.2 i

/-- A pair of new layers adds 6300 times the old dilation to the smaller degree. -/
theorem balanced_105 (j : ℕ) : Balanced (105 * 11 ^ (2*j)) := by
  induction j with
  | zero =>
    norm_num
    refine ⟨{5,105},?_,?_⟩
    · simp [Finset.subset_iff,Nat.mem_divisors]
    · norm_num [phi5,phi105]
  | succ j ih =>
    obtain ⟨s,hs,he⟩ := ih
    obtain ⟨t,ht,ht'⟩ := lift_block (2*j)
    have hd : Disjoint s t := disjoint_left.mpr fun _ hm hn =>
      (ht _ hn).2 (Nat.dvd_of_mem_divisors (hs hm))
    rw [show 105 * 11 ^ (2*(j+1)) = 12705 * 11 ^ (2*j) by
      rw [Nat.mul_add,pow_add]; ring]
    refine ⟨s ∪ t,union_subset ?_ ?_,?_⟩
    · exact hs.trans (Nat.divisors_subset_of_dvd (by positivity)
        (mul_dvd_mul (by decide : (105:ℕ) ∣ 12705) (dvd_refl _)))
    · exact fun _ hm => Nat.mem_divisors.mpr ⟨(ht _ hm).1,by positivity⟩
    · rw [sum_union hd,ht']
      change 2 * (s.sum Nat.totient + 6300 * 11^(2*j)) + 1 = _
      linarith only [he]

theorem Balanced.signs {h : ℕ} (hb : Balanced h) :
    ∃ σ : ℕ → ℤ, (∀ d, σ d = -1 ∨ σ d = 1) ∧
      ∑ d ∈ h.divisors, σ d * (Nat.totient d : ℤ) = 1 := by
  obtain ⟨s,hs,he⟩ := hb
  let σ : ℕ → ℤ := fun d => if d ∈ s then -1 else 1
  refine ⟨σ,fun d => by simp only [σ]; split <;> simp,?_⟩
  have hd := Finset.sum_sdiff hs (f := Nat.totient)
  rw [Nat.sum_totient] at hd
  rw [← Finset.sum_sdiff hs]
  have h₁ : ∑ d ∈ h.divisors \ s, σ d * (Nat.totient d : ℤ) =
      ((h.divisors \ s).sum Nat.totient : ℕ) := by
    push_cast
    exact sum_congr rfl fun d hd => by simp [σ,(mem_sdiff.mp hd).2]
  have h₂ : ∑ d ∈ s, σ d * (Nat.totient d : ℤ) = -((s.sum Nat.totient : ℕ) : ℤ) := by
    push_cast
    rw [← Finset.sum_neg_distrib]
    exact sum_congr rfl fun d hd => by simp [σ,hd]
  rw [h₁,h₂]
  change (h.divisors \ s).sum Nat.totient + s.sum Nat.totient = h at hd
  clear h₁ h₂
  omega

end BeyondBox.DoublePell
