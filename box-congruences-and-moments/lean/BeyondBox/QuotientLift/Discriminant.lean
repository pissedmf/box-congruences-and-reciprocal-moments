module

public import BeyondBox.QuotientLift.Marking
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Tame inertia and the product of the orbit norms
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

variable {G J I Γ U : Type*} [Group G] [Group J] [Group Γ]
variable {D : Coordinates G J I} {q : Γ →* J}

open Finset

variable [TopologicalSpace Γ]

/-- A continuous finite quotient, lying over the prescribed quotient map. -/
structure Realization (π : G →* J) (q : Γ →* J) (f : Γ →* G) : Prop where
  onto : Surjective f
  cont : OpenKernel f
  over : ∀ s, π (f s) = q s

/-- Arithmetic inputs, stated one prime at a time. `wild` is a fixed-degree
local bound and `tame` is the usual tame different formula in the regular
action. Neither statement contains an estimate for the number of fields. -/
structure Arithmetic (π : G →* J) (q : Γ →* J) where
  disc : Subgroup Γ → ℕ
  inertia : ℕ → Subgroup Γ
  bad : Finset ℕ
  prime : ∀ p ∈ bad, Nat.Prime p
  exponent : ℕ → ℕ
  ker : ∀ p : ℕ, p.Prime → p ∉ bad → inertia p ≤ q.ker
  pos : ∀ f, Realization π q f → 0 < disc f.ker
  wild : ∀ f, Realization π q f → ∀ p ∈ bad, (disc f.ker).factorization p ≤ exponent p
  cyclic : ∀ f, Realization π q f → ∀ p : ℕ, p.Prime → p ∉ bad → IsCyclic ((inertia p).map f)
  tame : ∀ f, Realization π q f → ∀ p : ℕ, p.Prime → p ∉ bad →
    (disc f.ker).factorization p * Nat.card ((inertia p).map f) =
      Nat.card G * (Nat.card ((inertia p).map f) - 1)

namespace Arithmetic

variable {π : G →* J} (L : Arithmetic π q)

def exceptional := ∏ p ∈ L.bad, p ^ L.exponent p

lemma exceptional_pos : 0 < L.exceptional :=
  prod_pos fun p hp ↦ pow_pos (L.prime p hp).pos _

lemma local_exponent {f : Γ →* G} (hf : Realization π q f)
    {p : ℕ} (hp : p ∈ (L.disc f.ker).primeFactors) (hb : p ∉ L.bad)
    (hsq : ∀ s ∈ L.inertia p, f s ^ 2 = 1) :
    Nat.card ((L.inertia p).map f) = 2 ∧
      (L.disc f.ker).factorization p = Nat.card G / 2 ∧ ∃ s ∈ L.inertia p, f s ≠ 1 := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have he := L.tame f hf p hpr hb
  have hpos := hpr.factorization_pos_of_dvd (L.pos f hf).ne' (Nat.dvd_of_mem_primeFactors hp)
  let K := (L.inertia p).map f
  have : IsCyclic K := L.cyclic f hf p hpr hb
  obtain ⟨y,hy⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K)
  obtain ⟨s,hs,hys⟩ := y.property
  have ho : orderOf (f s) = Nat.card K := by rw [hys, Subgroup.orderOf_coe, hy]
  have hd : Nat.card K ∣ 2 := ho ▸ orderOf_dvd_iff_pow_eq_one.mpr (hsq s hs)
  have hk := (Nat.dvd_prime Nat.prime_two).mp hd
  change _ * Nat.card K = Nat.card G * (Nat.card K - 1) at he
  have hk2 : Nat.card K = 2 := hk.resolve_left fun h ↦ by simp [h,hpos.ne'] at he
  rw [hk2] at he ho
  refine ⟨hk2, by simp at he; omega, s, hs, fun h ↦ ?_⟩
  simp [h] at ho

/-- Distinct good ramified primes need divide the product of norms only once. -/
theorem disc_le {f : Γ →* G} (hf : Realization π q f) {N : ℕ} (hN : 0 < N)
    (hl : ∀ p : ℕ, p.Prime → p ∉ L.bad → ∀ s ∈ L.inertia p, f s ^ 2 = 1 ∧ (f s ≠ 1 → p ∣ N)) :
    L.disc f.ker ≤ L.exceptional * N ^ (Nat.card G / 2) := by
  apply Nat.le_of_dvd (Nat.mul_pos L.exceptional_pos (pow_pos hN _))
  let d := L.disc f.ker
  let B := d.primeFactors.filter (· ∈ L.bad)
  let T := d.primeFactors.filter (· ∉ L.bad)
  have ht (p : ℕ) (hp : p ∈ T) :
      d.factorization p = Nat.card G / 2 ∧ p ∈ N.primeFactors := by
    obtain ⟨hp',hb⟩ := mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hp'
    have he := L.local_exponent hf hp' hb (fun s h ↦ (hl _ hpr hb s h).1)
    obtain ⟨s,hs,hs'⟩ := he.2.2
    exact ⟨he.2.1, hpr.mem_primeFactors ((hl _ hpr hb s hs).2 hs') hN.ne'⟩
  have hd : d = (∏ p ∈ B, p ^ d.factorization p) * ∏ p ∈ T, p ^ d.factorization p := by
    unfold B T
    rw [prod_filter_mul_prod_filter_not]
    exact Nat.prod_primeFactors_pow_factorization (L.pos f hf).ne'
  change d ∣ _
  rw [hd]
  apply mul_dvd_mul
  · have hB : B ⊆ L.bad := fun _ hp ↦ (mem_filter.mp hp).2
    exact dvd_trans (prod_dvd_prod_of_subset _ _ _ hB)
      (prod_dvd_prod_of_dvd _ _ fun p hp ↦ pow_dvd_pow p (L.wild f hf p hp))
  · have he : (∏ p ∈ T, p ^ d.factorization p) = (∏ p ∈ T, p) ^ (Nat.card G / 2) := by
      rw [← Finset.prod_pow]
      exact prod_congr rfl fun p hp ↦ by rw [(ht p hp).1]
    rw [he]
    exact pow_dvd_pow_of_dvd (dvd_trans (prod_dvd_prod_of_subset _ _ _
      (show T ⊆ N.primeFactors from fun p hp ↦ (ht p hp).2)) (Nat.prod_primeFactors_dvd N)) _

end Arithmetic

namespace Coordinates.Chart.Roots

variable {C : D.Chart q U} (R : C.Roots)

omit [TopologicalSpace Γ] in
/-- On inertia trivial in the quotient the coordinate maps are ordinary
homomorphisms. Conjugating the labels does not change the square test. -/
lemma inertia {s : Γ} (hs : q s = 1) (hsq : ∀ i, (R.raw s i) ^ 2 = 1) :
    R.lift s ^ 2 = 1 ∧ (R.lift s ≠ 1 → ∃ i, R.raw s i ≠ 1) := by
  constructor
  · rw [sq]
    apply D.ext
    · rw [map_mul, R.proj_lift, hs, map_one, one_mul]
    intro i
    rw [D.p_mul_ker _ _ ((R.proj_lift _).trans hs), R.p_lift, transport, act_ker hs, D.p_one]
    change MulAut.conj (C.label i) (R.raw s i) * MulAut.conj (C.label i) (R.raw s i) = 1
    rw [← sq, ← map_pow, hsq, map_one]
  · intro hn
    by_contra! hh
    apply hn
    apply D.ext
    · rw [R.proj_lift, hs, map_one]
    intro i
    rw [R.p_lift, transport, act_ker hs, hh, mul_one, mul_inv_cancel, D.p_one]

end Coordinates.Chart.Roots
end BeyondBox.QuotientLift
