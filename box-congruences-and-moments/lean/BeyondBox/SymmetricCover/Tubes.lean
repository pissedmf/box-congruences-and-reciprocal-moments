module

public import BeyondBox.SymmetricCover.Local

/-!
# Local lifting and the two odd-prime residue balls
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {R : Type*} [CommRing R] {p t x y b : R} {n : ℕ}

theorem prime_pow_cancel [IsDomain R] (hp : Prime p) (hy : ¬p ∣ y) :
    p ^ n ∣ x * y ↔ p ^ n ∣ x := by
  constructor
  · induction n generalizing x with
    | zero => simp
    | succ n ih =>
      intro e
      have hx := (hp.dvd_or_dvd (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero n)) e)).resolve_right hy
      obtain ⟨u, rfl⟩ := hx
      rw [pow_succ', mul_assoc] at e
      obtain ⟨v, hv⟩ := e
      rw [mul_assoc] at hv
      obtain ⟨w, hw⟩ := ih (x := u) ⟨v, mul_left_cancel₀ hp.ne_zero hv⟩
      exact ⟨w, by rw [hw, pow_succ', mul_assoc]⟩
  · intro e
    exact dvd_mul_of_dvd_left e _

theorem lifted_nonzero (hp : Prime p) (hb : p ∣ b) (hn : 0 < n)
    (h : p ^ n ∣ x ^ 2 - 1 - b) : ¬p ∣ x := by
  have h₀ := dvd_trans (dvd_pow_self p hn.ne') h
  have h₁ := (dvd_sub_left hb).mp h₀
  intro e
  exact hp.not_dvd_one ((dvd_sub_right (dvd_trans e (dvd_pow_self x (by decide)))).mp h₁)

/-- Finite Newton lifting from 1. Only units of the coefficient ring are inverted. -/
theorem circle_lift (hp : Prime p) (hu : ∀ z : R, ¬p ∣ z → IsUnit z)
    (hp2 : ¬p ∣ (2 : R)) (hb : p ∣ b) (hn : 0 < n) :
    ∃ x : R, p ^ n ∣ x ^ 2 - 1 - b := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · subst n
      exact ⟨1, by simpa using hb⟩
    have hpos := Nat.pos_of_ne_zero he
    obtain ⟨x, hx⟩ := ih hpos
    have hxu := lifted_nonzero hp hb hpos hx
    have hu' := hu (2 * x) (fun e => (hp.dvd_or_dvd e).elim hp2 hxu)
    obtain ⟨z, hz⟩ := hx
    obtain ⟨t, rfl⟩ := (hu'.dvd : 2 * x ∣ z)
    refine ⟨x - p ^ n * t, ?_⟩
    rw [show (x - p ^ n * t) ^ 2 - 1 - b = p ^ (n + n) * t ^ 2 by
      rw [pow_add]; linear_combination hz]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

def ball (p x : R) (n : ℕ) := {t | p ^ n ∣ t - x}
def circle (p b : R) (n : ℕ) := {t | p ^ n ∣ t ^ 2 - 1 - b}

theorem circle_decomposition [IsDomain R] (hp : Prime p) (hu : ∀ z : R, ¬p ∣ z → IsUnit z)
    (hp2 : ¬p ∣ (2 : R)) (hb : p ∣ b) (hn : 0 < n) :
    ∃ x : R, circle p b n = ball p x n ∪ ball p (-x) n ∧
      Disjoint (ball p x n) (ball p (-x) n) := by
  obtain ⟨x, hx⟩ := circle_lift hp hu hp2 hb hn
  have hxu := lifted_nonzero hp hb hn hx
  have sep (t : R) (e : p ∣ t - x) (e' : p ∣ t - -x) : False := by
    have h : p ∣ 2 * x := by
      rw [show 2 * x = t - -x - (t - x) by ring]
      exact dvd_sub e' e
    exact (hp.dvd_or_dvd h).elim hp2 hxu
  refine ⟨x, ?_, ?_⟩
  · ext t
    change p ^ n ∣ t ^ 2 - 1 - b ↔ p ^ n ∣ t - x ∨ p ^ n ∣ t - -x
    rw [← dvd_sub_left hx, show t ^ 2 - 1 - b - (x ^ 2 - 1 - b) =
      (t - x) * (t - -x) by ring]
    constructor
    · intro ht
      by_cases e : p ∣ t - x
      · exact Or.inl ((prime_pow_cancel hp (sep t e)).mp ht)
      · rw [mul_comm] at ht
        exact Or.inr ((prime_pow_cancel hp e).mp ht)
    · exact fun h => h.elim (fun e => dvd_mul_of_dvd_left e _) (fun e => dvd_mul_of_dvd_right e _)
  · refine Set.disjoint_left.mpr (fun {t} ht ht' => ?_)
    exact sep t (dvd_trans (dvd_pow_self p hn.ne') ht) (dvd_trans (dvd_pow_self p hn.ne') ht')

end BeyondBox.SymmetricCover
