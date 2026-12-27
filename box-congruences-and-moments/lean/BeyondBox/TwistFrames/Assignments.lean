module

public import BeyondBox.TwistFrames.Colors
public import BeyondBox.TwistEuler.Assignment

/-!
# Determination of the profile by a single projective root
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

/-- The extension to modulus zero is irrelevant to the sieve. -/
def assignment (u : ℕ) (r : Root) : P n D.bad :=
  if h : 0 < u then
    (exists_profile D.bad h.ne' (fun p => D.color p (down p r))).choose
  else (exists_profile D.bad one_ne_zero (fun _ => (0 : Fin (n+1)))).choose

theorem assignment_spec {u : ℕ} (hu : 0 < u) (r : Root) :
    m (D.assignment u r) = u ∧
    ∀ p ∈ u.primeFactors, p ∉ D.bad → ((D.assignment u r).val p).i = D.color p (down p r) := by
  simp only [assignment,hu,↓reduceDIte]
  exact (exists_profile D.bad hu.ne' (fun p => D.color p (down p r))).choose_spec

def rule (q : P n D.bad) (p : ℕ) (r : Root) : Prop :=
  p ∈ (m q).primeFactors → p ∉ D.bad → (q.val p).i = D.color p r

def lift (q : P n D.bad) (k : ℕ) := restricted A B (D.rule q) (m q*k)

theorem assignment_eq (q : P n D.bad) (r : Root) :
    D.assignment (m q) r = q ↔ ∀ p ∈ (m q).primeFactors, D.rule q p (down p r) := by
  obtain ⟨he,hf⟩ := D.assignment_spec (m_pos q) r
  constructor
  · intro h p hp _ hs
    have heq := hf p hp hs
    rwa [h] at heq
  · intro h
    apply uniqueness_of_m_and_good_indices he
    rw [he]
    exact fun p hp hs => (hf p hp hs).trans (h p hp hp hs).symm

theorem lift_mem {q : P n D.bad} {k : ℕ} {r : Root} (hr : IsRoot A B (m q*k) r) :
    r ∈ D.lift q k ↔ D.assignment (m q) (down (m q) r) = q := by
  have hd := dvd_mul_right (m q) k
  rw [lift, restricted_mem,D.assignment_eq]
  constructor
  · intro h p hp
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    rw [down_trans h2 hd hr]
    exact h.2 _ (Nat.mem_primeFactors.mpr ⟨h1,h2.trans hd,hr.1.ne'⟩)
  · intro h
    refine ⟨hr,fun p _ hp hs => ?_⟩
    have hh := h p hp
    rw [down_trans (Nat.mem_primeFactors.mp hp).2.1 hd hr] at hh
    exact hh hp hs

theorem lift_one (q : P n D.bad) :
    D.lift q 1 = (rootSet A B (m q)).filter fun r => D.assignment (m q) r = q := by
  ext r
  simp only [lift,mul_one,restricted_mem,mem_filter,root_mem,D.assignment_eq]

theorem lift_spec {q : P n D.bad} {k : ℕ} {r : Root} (hr : r ∈ D.lift q k) :
    IsRoot A B (m q*k) r := (restricted_mem.mp hr).1

end Colors

end BeyondBox.TwistFrames
