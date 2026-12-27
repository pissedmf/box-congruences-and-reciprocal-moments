module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Tactic.Abel

/-!
# Lifting full residue matrix actions on finite subgroups
-/

@[expose] public section

noncomputable section

open Function
open scoped Classical

namespace BeyondBox.TwistRank

variable {V : Type*} [AddCommGroup V]

def rows (a b c d : ℤ) (x : V × V) : V × V :=
  (a • x.1 + b • x.2, c • x.1 + d • x.2)

/-- Modulo each prime dividing the annihilator, every matrix of
coefficients lifts to an integral combination preserving the subgroup.
Here the four coefficients are arbitrary, so this is full matrix span. -/
def FullResidue (S : AddSubgroup (V × V)) (M : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ M → ∀ a b c d : ℤ, ∃ i j k l : ℤ,
    ∀ x ∈ S, rows (a - i*p) (b - j*p) (c - k*p) (d - l*p) x ∈ S

theorem lift_rows (S : AddSubgroup (V × V)) (M : ℕ) (h : FullResidue S M)
    (n : ℕ) (hn : 0 < n) (hd : n ∣ M) (x : V × V) (hx : x ∈ S)
    (hz : n • x = 0) (a b c d : ℤ) : rows a b c d x ∈ S := by
  induction n using Nat.strong_induction_on generalizing x a b c d with
  | ind n ih =>
    by_cases h1 : n = 1
    · rw [h1, one_smul] at hz
      simp [hz, rows]
      exact S.zero_mem
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨i, j, k, l, hi⟩ := h p hp (dvd_trans hpn hd) a b c d
    have hlt := Nat.div_lt_self hn hp.one_lt
    have hn' := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
    have hd' : n / p ∣ M := dvd_trans
      (show n / p ∣ n from ⟨p, (Nat.div_mul_cancel hpn).symm⟩) hd
    have hz' : (n / p) • (p • x) = 0 := by rw [← mul_smul, Nat.div_mul_cancel hpn, hz]
    have ht := ih _ hlt hn' hd' _ (S.nsmul_mem hx p) hz' i j k l
    have he : rows (a-i*p) (b-j*p) (c-k*p) (d-l*p) x + rows i j k l (p • x) =
        rows a b c d x := by
      rw [show p • x = (p • x.1, p • x.2) from rfl]
      apply Prod.ext <;> simp only [rows, Prod.fst_add, Prod.snd_add,
        sub_smul, mul_smul, natCast_zsmul] <;> abel
    exact he ▸ S.add_mem (hi x hx) ht

/-- With the multiplicity space in each row, the subgroup consists of
two arbitrary rows in a single common additive subgroup. -/
theorem common_rows (S : AddSubgroup (V × V)) (M : ℕ) (hm : 0 < M)
    (hz : ∀ x ∈ S, M • x = 0) (h : FullResidue S M) :
    ∃ L : AddSubgroup V, ∀ x y : V, (x,y) ∈ S ↔ x ∈ L ∧ y ∈ L := by
  let L : AddSubgroup V :=
    { carrier := {x | (x,0) ∈ S}
      zero_mem' := S.zero_mem
      add_mem' := by
        intro a b ha hb
        change (a+b, (0 : V)) ∈ S
        simpa using S.add_mem (show (a,0) ∈ S from ha) (show (b,0) ∈ S from hb)
      neg_mem' := by
        intro a ha
        change (-a, (0 : V)) ∈ S
        simpa using S.neg_mem (show (a,0) ∈ S from ha) }
  have move (x : V × V) (hx : x ∈ S) :=
    lift_rows S M h M hm dvd_rfl x hx (hz x hx)
  refine ⟨L, fun x y => ?_⟩
  change (x,y) ∈ S ↔ (x,(0 : V)) ∈ S ∧ (y,(0 : V)) ∈ S
  constructor
  · intro hxy
    exact ⟨by simpa [rows] using move (x,y) hxy 1 0 0 0,
      by simpa [rows] using move (x,y) hxy 0 1 0 0⟩
  · rintro ⟨hx, hy⟩
    have hy' : ((0 : V),y) ∈ S := by simpa [rows] using move (y,0) hy 0 0 1 0
    simpa using S.add_mem hx hy'

end BeyondBox.TwistRank
