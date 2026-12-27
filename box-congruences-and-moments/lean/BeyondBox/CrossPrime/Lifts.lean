module

public import BeyondBox.CrossPrime.Affine

/-!
# At most three extensions of a prescribed affine root
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossPrime

open TwistAsymptotic TwistRootBounds

variable {A B : ℤ} {p q : ℕ}

private theorem lift_unique {x y : ℤ} (hp : p.Prime)
    (hg : ¬(p:ℤ) ∣ disc A B) (hq : 0 < q)
    (hx : ((p:ℤ)*q)^2 ∣ f A B x) (hy : ((p:ℤ)*q)^2 ∣ f A B y)
    (h₁ : (q:ℤ)^2 ∣ y-x) (h₂ : (p:ℤ) ∣ y-x) :
    ((p:ℤ)*q)^2 ∣ y-x := by
  let D := disc A B + (y-x)*((y+2*x)*coef A B x)
  have hc : IsCoprime ((p:ℤ)^2) D := by
    apply IsCoprime.pow_left
    apply coprime_of_prime hp
    intro he
    exact hg ((dvd_add_left (dvd_mul_of_dvd_left h₂ _)).mp he)
  have hw : ((p:ℤ)*q)^2 ∣ (y-x)*D := diff_disc hx hy
  obtain ⟨k,hk⟩ := h₁
  rw [mul_pow,mul_comm ((p:ℤ)^2),hk,mul_assoc] at hw
  have hk' : (p:ℤ)^2 ∣ k := hc.dvd_of_dvd_mul_right
    ((mul_dvd_mul_iff_left (show (q:ℤ)^2 ≠ 0 by positivity)).mp hw)
  rw [mul_pow,mul_comm ((p:ℤ)^2),hk]
  exact mul_dvd_mul_left _ hk'

/-- The reduction modulo the new prime separates all lifts, even when
the new prime already divides the original modulus. -/
theorem lifts (hp : p.Prime) (hg : ¬ (p:ℤ) ∣ 4*A^3 + 27*B^2) (hq : 0 < q) (θ : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ 3 ∧ (∀ y ∈ S, (q:ℤ)^2 ∣ (y:ℤ) - θ) ∧
      ∀ a b : ℕ, a.Coprime b → (q:ℤ)^2 ∣ (a:ℤ) - (θ:ℤ)*b →
        ((p:ℤ)*q)^2 ∣ binary A B a b →
        ∃ y ∈ S, ((p:ℤ)*q)^2 ∣ (a:ℤ) - (y:ℤ)*b := by
  let m := (p*q)^2
  have hm : 0 < m := pow_pos (Nat.mul_pos hp.pos hq) _
  have hq' : (q:ℤ)^2 ∣ (m:ℤ) := by
    simp only [m,Int.natCast_pow,Int.natCast_mul,mul_pow]
    exact dvd_mul_left _ _
  let S := (roots A B m).filter fun y : ℕ => (q:ℤ)^2 ∣ (y:ℤ) - θ
  refine ⟨S,?_,fun _ hy => (mem_filter.mp hy).2,?_⟩
  · refine (card_le_card_of_injOn (fun y => y % p) ?_ ?_).trans (field_card A B hp)
    · exact fun _ hy => reduce hp.pos ((dvd_mul_right p q).trans
        (dvd_pow_self _ (by decide : 2 ≠ 0))) (mem_filter.mp hy).1
    intro x hx y hy he
    obtain ⟨hx',hx₁⟩ := mem_filter.mp hx
    obtain ⟨hy',hy₁⟩ := mem_filter.mp hy
    obtain ⟨hx₀,hx₂⟩ := roots_mem.mp hx'
    obtain ⟨hy₀,hy₂⟩ := roots_mem.mp hy'
    have h : x ≡ y [MOD m] := by
      rw [Nat.modEq_iff_dvd]
      simp only [m,Int.natCast_pow,Int.natCast_mul] at hx₂ hy₂ ⊢
      exact lift_unique hp hg hq hx₂ hy₂ (by simpa using dvd_sub hy₁ hx₁)
        (Nat.modEq_iff_dvd.mp he)
    exact h.eq_of_lt_of_lt hx₀ hy₀
  intro a b hab hθ h
  have hd : (m:ℤ) ∣ binary A B a b := by simpa [m] using h
  obtain ⟨y,hy,hb⟩ := root_of_pair hm hab hd
  refine ⟨y,mem_filter.mpr ⟨hy,?_⟩,by simpa [m] using hb⟩
  have hu := (indivisible hab hd).of_isCoprime_of_dvd_left hq'
  apply hu.dvd_of_dvd_mul_right
  rw [sub_mul]
  simpa using dvd_sub hθ (hq'.trans hb)

end BeyondBox.CrossPrime
