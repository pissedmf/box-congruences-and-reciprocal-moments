module

public import BeyondBox.CrossOutput.Bounds
public import BeyondBox.CrossOutput.Divisibility

/-!
# Primitive squarefree outputs and recovery of the congruence root
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.CrossBase BeyondBox.TwistAsymptotic
open scoped Classical

namespace BeyondBox.CrossOutput

variable {A B : ℤ} {P : ℕ} {s : Scale} {y y' : Entry}

theorem primitive (h : Survives A B (K A B) P s y) :
    y.2.1.Coprime (b y.1 y.2) := by
  have hu : y.2.1.Coprime y.2.2 :=
    Nat.coprime_of_dvd fun p hp ha hu => h.joint p hp ⟨ha,hu⟩
  exact h.jcop.symm.mul_right (hu.pow_right 2)

theorem numerator (h : Survives A B (K A B) P s y) :
    ∃ e : ℕ, G A B y.1 y.2 = (e:ℤ) * (y.1.q:ℤ)^2 ∧ Squarefree e := by
  obtain ⟨n,hn⟩ := G_dvd h.good h.test
  have hg := G_pos h.good h.test.toInBox
  rw [hn] at hg
  have hn' : 0 < n := pos_of_mul_pos_right hg (sq_nonneg _)
  have hnum : G A B y.1 y.2 = (n.toNat:ℤ) * (y.1.q:ℤ)^2 := by
    rw [Int.toNat_of_nonneg hn'.le,mul_comm,← hn]
  refine ⟨n.toNat,hnum,Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
  intro p hp hd
  apply h.square p hp (primitive h)
  rw [SqBad,hnum,mul_pow]
  rw [← sq] at hd
  exact mul_dvd_mul (by exact_mod_cast hd) dvd_rfl

def make (h : Survives A B (K A B) P s y) : Candidate A B where
  a := y.2.1
  b := b y.1 y.2
  j := y.1.j
  u := y.2.2
  q := y.1.q
  e := (numerator h).choose
  u_pos := u_pos h.test.toInBox
  q_pos := Nat.pos_of_ne_zero h.good.qfree.ne_zero
  primitive := primitive h
  j_free := h.good.jfree
  e_free := (numerator h).choose_spec.2
  denominator := rfl
  numerator := (numerator h).choose_spec.1

private theorem residue (h : Survives A B (K A B) P s y) :
    Nat.ModEq (y.1.q^2) (y.1.θ * b y.1 y.2) y.2.1 := by
  rw [Nat.modEq_iff_dvd,b,Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,←mul_assoc]
  exact h.test.cong

theorem recover (h : Survives A B (K A B) P s y) (h' : Survives A B (K A B) P s y')
    (e : make h = make h') : y = y' := by
  have hj : y.1.j = y'.1.j := congrArg Candidate.j e
  have hq : y.1.q = y'.1.q := congrArg Candidate.q e
  have ha : y.2.1 = y'.2.1 := congrArg Candidate.a e
  have hu : y.2.2 = y'.2.2 := congrArg Candidate.u e
  have hb : b y.1 y.2 = b y'.1 y'.2 := congrArg Candidate.b e
  have h₁ := residue h
  have hθ := h.good.theta
  rw [hq,ha,hb] at h₁
  rw [hq] at hθ
  have hm := Nat.ModEq.cancel_right_of_coprime (h'.qcop.pow_left 2)
    (h₁.trans (residue h').symm)
  exact Sigma.ext (Triple.ext hj hq (hm.eq_of_lt_of_lt hθ h'.good.theta))
    (heq_of_eq (Prod.ext ha hu))

end BeyondBox.CrossOutput
