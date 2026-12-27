module

public import BeyondBox.GranvilleCount.CRT

/-!
# The square-divisibility events on one or two coordinates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.GranvilleCount

variable {X : Type} {R : ℕ → Type} [∀ q, AddCommGroup (R q)]
  {S : CRTSystem X R} {g : X → ℤ} {r : X → ℕ} {p q u h i : ℕ}

structure Compatible (S : CRTSystem X R) (g : X → ℤ) (r : X → ℕ) : Prop where
  value : ∀ q x y, S.c q x = S.c q y → g x ≡ g y [ZMOD q]
  prim : ∀ q x y, S.c q x = S.c q y → Nat.gcd (r x) q = Nat.gcd (r y) q

def event (g : X → ℤ) (r : X → ℕ) (p h : ℕ) (x : X) : Prop :=
  p^(2*h) ∣ (g x).natAbs ∧ (r x).Coprime p

def place (p h : ℕ) := p^(max 1 (2*h))

theorem place_zero (p : ℕ) : place p 0 = p := by simp [place]
theorem place_pos (p : ℕ) (hh : 0 < h) : place p h = p^(2*h) := by
  rw [place, max_eq_right (by omega)]

theorem Compatible.periodic (hc : Compatible S g r) (p h : ℕ) :
    S.Periodic (place p h) (event g r p h) := by
  have hp : S.Periodic p (fun x ↦ (r x).Coprime p) := by
    intro x y he
    dsimp only
    rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, hc.prim p x y he]
  have hd : S.Periodic (p^(2*h)) (fun x ↦ p^(2*h) ∣ (g x).natAbs) := by
    intro x y he
    have hxy := hc.value _ _ _ he
    have hd' (z : ℤ) : p^(2*h) ∣ z.natAbs ↔ z ≡ 0 [ZMOD (p^(2*h):ℕ)] := by
      rw [Int.modEq_zero_iff_dvd, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    dsimp only
    rw [hd', hd']
    exact ⟨hxy.symm.trans, hxy.trans⟩
  intro x y hxy
  exact and_congr (hd.lift (pow_dvd_pow p (le_max_right _ _)) x y hxy)
    (hp.lift (dvd_pow_self p (show max 1 (2*h) ≠ 0 by omega)) x y hxy)

def probability (S : CRTSystem X R) (g : X → ℤ) (r : X → ℕ) (p h : ℕ) : ℝ :=
  S.prob (place p h) (event g r p h)

theorem Compatible.antitone (hc : Compatible S g r) (hp : p.Prime) :
    Antitone (probability S g r p) := by
  intro i h hi
  have hd : place p i ∣ place p h :=
    pow_dvd_pow _ (max_le_max le_rfl (Nat.mul_le_mul_left 2 hi))
  have hn : place p h ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [probability, probability, ← S.prob_lift hd hn (hc.periodic p i)]
  exact S.prob_mono _ fun x hx ↦
    ⟨dvd_trans (pow_dvd_pow _ (Nat.mul_le_mul_left 2 hi)) hx.1,hx.2⟩

theorem Compatible.disintegrate (hc : Compatible S g r)
    (hu : u ≠ 0) (hq : q ≠ 0) (hd : u^2 ∣ q) :
    S.prob q (fun x ↦ u^2 ∣ (g x).natAbs ∧ (r x).Coprime q) =
      ∏ p ∈ q.primeFactors, probability S g r p (u.factorization p) := by
  have h₀ := pow_ne_zero 2 hu
  let P := fun p ↦ event g r p (u.factorization p)
  have he : (fun x ↦ u^2 ∣ (g x).natAbs ∧ (r x).Coprime q) =
      (fun x ↦ ∀ p ∈ q.primeFactors, P p x) := by
    funext x
    rw [factor_dvd h₀ hq hd, factor_coprime hq]
    simp only [Nat.factorization_pow, smul_apply, smul_eq_mul, P, event, forall_and]
  have hd' (p : ℕ) (hp : p ∈ q.primeFactors) :
      place p (u.factorization p) ∣ p^(q.factorization p) := by
    have hg := (Nat.factorization_le_iff_dvd h₀ hq).mpr hd p
    simp only [Nat.factorization_pow, smul_apply, smul_eq_mul] at hg
    exact pow_dvd_pow _ (max_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)) hg)
  rw [he, S.prob_primes hq P (fun p hp ↦ (hc.periodic p _).lift (hd' p hp))]
  exact prod_congr rfl fun p hp ↦ S.prob_lift (hd' p hp)
    (pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero) (hc.periodic p _)

end BeyondBox.GranvilleCount
