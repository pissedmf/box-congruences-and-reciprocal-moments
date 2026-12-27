module

public import BeyondBox.TwistFrames.Assignments
public import BeyondBox.TwistRootBounds.Reduction
public import BeyondBox.TwistEuler.LocalData

/-!
# Local factor counts with the assigned good primes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

open BeyondBox.TwistEuler

variable {n : ℕ} {A B : ℤ} {J : Finset (Fin (n+1))} (D : Colors A B J)

namespace Colors

open BeyondBox.TwistRootBounds

variable {p h : ℕ} (q : P n D.bad)

theorem bounds (hd : 4*A^3 + 27*B^2 ≠ 0) : Bounds D.r (R A B) D.bad where
  total := by
    intro p hp hs
    have he := good_card hp (show 0 < (1:ℕ) by decide) (D.good p hp hs)
    rw [pow_one] at he
    rw [D.total,he]
    have := field_card A B hp
    omega
  first := fun p hp _ => by rw [R,pow_one]; exact base_lt hp
  lift := fun _ hp _ _ hh => bad_nonneg hp hh
  bounded := fun _ hp _ => ⟨_,fun _ hh => prime_power_bound hd hp hh⟩

def number (p h : ℕ) := (restricted A B (D.rule q) (p^h)).card

@[simp] theorem number_zero (p : ℕ) : D.number q p 0 = 1 := by
  rw [number,pow_zero,restricted_one]

theorem number_good (hp : p.Prime) (hh : 0 < h) (hs : p ∉ D.bad)
    (hm : p ∈ (m q).primeFactors) : D.number q p h = D.r p (q.val p).i := by
  have hb := good_root_bij hp hh (D.good p hp hs)
  have hs1 (r) : r ∈ restricted A B (D.rule q) (p^h) ↔
      r ∈ rootSet A B (p^h) ∧ D.color p (down p r) = (q.val p).i := by
    simp only [restricted,mem_filter,Nat.primeFactors_prime_pow hh.ne' hp,mem_singleton,forall_eq]
    exact and_congr_right fun _ => ⟨fun h => (h hm hs).symm, fun h _ _ => h.symm⟩
  refine card_nbij (down p) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx,hx'⟩ := (hs1 _).mp hx
    exact mem_filter.mpr ⟨hb.1 hx,hx'⟩
  · intro x hx y hy
    exact hb.2.1 ((hs1 _).mp hx).1 ((hs1 _).mp hy).1
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨y,hy,rfl⟩ := hb.2.2 hx
    exact ⟨y,(hs1 _).mpr ⟨hy,he⟩,rfl⟩

theorem number_free (hp : p.Prime) (hh : 0 < h)
    (hf : p ∉ (m q).primeFactors ∨ p ∈ D.bad) :
    D.number q p h = R A B p h := by
  rw [number,R,restricted,filter_true_of_mem]
  intro r _
  simp only [Nat.primeFactors_prime_pow hh.ne' hp,mem_singleton,forall_eq]
  intro hm hs
  exact (hf.elim (fun h => h hm) hs).elim

theorem number_at (p : ℕ) (hp : p ∈ q.val.support) :
    D.number q p (q.val p).h =
      if p ∈ D.bad then R A B p (q.val p).h else D.r p (q.val p).i := by
  have h1 := (q.property p hp).1
  have h2 := State.h_pos (Finsupp.mem_support_iff.mp hp)
  split
  · exact D.number_free q h1 h2 (Or.inr ‹_›)
  · exact D.number_good q h1 h2 ‹_› (by rwa [← support_eq])

theorem card_lift (k : ℕ) (hk : 0 < k) :
    (D.lift q k).card = ∏ p ∈ (m q*k).primeFactors, D.number q p ((m q*k).factorization p) :=
  restricted_factorization _ _ _ (mul_pos (m_pos q) hk)

theorem b_eq :
    b D.r (R A B) q = ((D.lift q 1).card:ℝ) / m q := by
  rw [b,D.card_lift q _ one_pos,mul_one,← support_eq,Nat.cast_prod]
  conv_rhs => rhs; rw [m_eq,Nat.cast_prod]
  rw [← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  rw [m_factorization,D.number_at q p hp,Nat.cast_pow]
  exact ite_eq_right (Finsupp.mem_support_iff.mp hp)

end Colors

end BeyondBox.TwistFrames
