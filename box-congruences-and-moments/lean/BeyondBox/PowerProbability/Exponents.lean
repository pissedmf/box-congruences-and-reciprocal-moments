module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public import BeyondBox.UniformLittlewood.Base
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Prime power boxes and recovery of exponents
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.UniformLittlewood
open scoped Classical

namespace BeyondBox.PowerProbability

variable {s : Finset ℕ} {S : Set ℕ} {m n p r L : ℕ}

/-- The box of vectors of exponents less than `L`. -/
def cube (s : Finset ℕ) (L : ℕ) := Fintype.piFinset (fun _ : s => range L)

/-- Product of the indicated prime powers. -/
def baseProd (s : Finset ℕ) (e : s → ℕ) : ℕ := ∏ p : s, (p : ℕ) ^ e p

theorem cube_mem {e : s → ℕ} : e ∈ cube s L ↔ ∀ p, e p < L := by
  simp [cube, Fintype.mem_piFinset]

theorem cube_card : (cube s L).card = L ^ s.card := by
  simp [cube, Fintype.card_piFinset]

theorem support_of_dvd (hn : 0 < n) (hs : Supported S n) (hd : m ∣ n) : Supported S m := by
  intro p hp
  obtain ⟨hp, hd', _⟩ := Nat.mem_primeFactors.mp hp
  exact hs _ (Nat.mem_primeFactors.mpr ⟨hp, hd'.trans hd, hn.ne'⟩)

theorem support_pow (hp : Nat.Prime p) (hs : p ∈ S) (k : ℕ) :
    Supported S (p ^ k) := by
  intro t ht
  obtain ⟨ht, hd, _⟩ := Nat.mem_primeFactors.mp ht
  have he := ((Nat.dvd_prime hp).mp (ht.dvd_of_dvd_pow hd)).resolve_left ht.ne_one
  exact he.symm ▸ hs

theorem support_mono (hs : Supported S n) {T : Set ℕ} (hst : S ⊆ T) : Supported T n :=
  fun p hp => hst (hs p hp)

variable (hs : ∀ p ∈ s, Nat.Prime p) (e : s → ℕ)
include hs

theorem base_pos : 0 < baseProd s e :=
  Finset.prod_pos fun p _ => pow_pos (hs _ p.property).pos _

theorem base_supported (h : (s : Set ℕ) ⊆ S) : Supported S (baseProd s e) := by
  unfold baseProd
  suffices ∀ t : Finset s, Supported S (∏ p ∈ t, (p : ℕ) ^ e p) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa only [prod_empty] using (supported_one (S := S))
  | @insert p t hpt ih =>
    rw [prod_insert hpt]
    exact supported_mul (support_pow (hs _ p.property) (h p.property) _) ih

theorem base_le (he : e ∈ cube s L) :
    baseProd s e ≤ (∏ p ∈ s, p) ^ L := by
  unfold baseProd
  rw [← Finset.prod_coe_sort s (fun p => p), ← prod_pow]
  exact prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    fun p _ => Nat.pow_le_pow_right (hs _ p.property).pos (cube_mem.mp he p).le

theorem base_exp (p : s) : (baseProd s e).factorization p = e p := by
  rw [baseProd, Nat.factorization_prod_apply (fun t _ => pow_ne_zero _ (hs _ t.property).ne_zero),
    sum_eq_single_of_mem p (mem_univ _), Nat.factorization_pow_self (hs _ p.property)]
  intro t _ hne
  rw [(hs _ t.property).factorization_pow, Finsupp.single_apply,
    ite_eq_right (show (p : ℕ) ≠ (t : ℕ) from fun h => hne (Subtype.ext h.symm))]

theorem base_exp_extra (hr : Nat.Prime r) (hr' : r ∉ s) (b : ℕ) (p : s) :
    (baseProd s e * r ^ b).factorization p = e p := by
  rw [Nat.factorization_mul (base_pos hs e).ne' (pow_ne_zero _ hr.ne_zero),
    add_apply, base_exp hs, hr.factorization_pow, Finsupp.single_apply,
    ite_eq_right (show (p : ℕ) ≠ r from fun h => hr' (h ▸ p.property)), add_zero]

omit hs in
theorem base_of_supported (hn : 0 < n) (hsn : Supported (s : Set ℕ) n) :
    baseProd s (fun p => n.factorization p) = n := by
  rw [baseProd, Finset.prod_coe_sort s (fun p => p ^ n.factorization p)]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn.ne']
  symm
  apply prod_subset
  · exact fun p hp => hsn p hp
  · intro p _ hp
    have hz : n.factorization p = 0 := by
      by_contra hne
      exact hp (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
    rw [hz, pow_zero]

omit hs

def halfMass (n : ℕ) : ℝ := (Real.sqrt n)⁻¹

def eulerBound (s : Finset ℕ) : ℝ := ∏ p : s, (1 - halfMass p)⁻¹

theorem halfMass_nonneg (n : ℕ) : 0 ≤ halfMass n := by
  unfold halfMass
  positivity

theorem halfMass_mul (m n : ℕ) : halfMass (m * n) = halfMass m * halfMass n := by
  rw [halfMass, Nat.cast_mul, Real.sqrt_mul (by positivity), mul_inv]
  rfl

theorem halfMass_pow (m n : ℕ) : halfMass (m ^ n) = halfMass m ^ n := by
  induction n with
  | zero => simp [halfMass]
  | succ n ih => rw [pow_succ, halfMass_mul, ih, pow_succ]

theorem halfMass_prod {ι : Type*} (t : Finset ι) (f : ι → ℕ) :
    halfMass (∏ i ∈ t, f i) = ∏ i ∈ t, halfMass (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [halfMass]
  | @insert a t hat ih => rw [prod_insert hat, prod_insert hat, halfMass_mul, ih]

include hs in
theorem cube_mass (L : ℕ) : ∑ e ∈ cube s L, halfMass (baseProd s e) ≤ eulerBound s := by
  simp only [cube, baseProd, halfMass_prod, halfMass_pow]
  rw [sum_prod_piFinset (range L) (fun p : s => fun k => halfMass p ^ k)]
  refine prod_le_prod₀ (fun p _ => sum_nonneg fun k _ => pow_nonneg (halfMass_nonneg _) _) ?_
  intro p _
  have h : (1 : ℝ) < p.val := by exact_mod_cast (hs _ p.property).one_lt
  have hp : halfMass p < 1 := by
    unfold halfMass
    exact inv_lt_one_of_one_lt₀ ((Real.lt_sqrt zero_le_one).mpr (by simpa using h))
  simpa only [Nat.Ico_zero_eq_range, pow_zero, one_div] using
    (geom_sum_Ico_le_of_lt_one (m := 0) (n := L) (halfMass_nonneg _) hp)

include hs in
/-- Every finite family of integers supported on the prime set has
uniformly bounded sum of reciprocal square roots. -/
theorem mass_bound (t : Finset ℕ)
    (ht : ∀ n ∈ t, 0 < n ∧ Supported (s : Set ℕ) n) :
    ∑ n ∈ t, halfMass n ≤ eulerBound s := by
  let L := t.sup id
  let e := fun n : ℕ => fun p : s => n.factorization p
  have he : ∀ n ∈ t, baseProd s (e n) = n :=
    fun n hn => base_of_supported (ht n hn).1 (ht n hn).2
  refine le_trans ?_ (cube_mass hs L)
  refine sum_le_sum_of_injOn e ?_ ?_ (fun n hn => (congrArg halfMass (he n hn)).symm.le)
    (fun _ _ _ => halfMass_nonneg _)
  · intro m hm n hn h
    exact (he m hm).symm.trans ((congrArg (baseProd s) h).trans (he n hn))
  · intro u hu
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hu
    exact cube_mem.mpr fun p => (Nat.factorization_lt _ (ht n hn).1.ne').trans_le (le_sup (f := id) hn)

end BeyondBox.PowerProbability

namespace BeyondBox.PowerProbability

variable {s : Finset ℕ} {r L : ℕ} {Y : ℝ}

/-- Multiply by a power of `r` to enter the final multiplicative interval. -/
theorem fill_interval (hr : Nat.Prime r) {x : ℝ} (hx : 0 < x) (h : x ≤ Y) :
    ∃ b : ℕ, x * (r : ℝ)^b ≤ Y ∧ Y < x * (r : ℝ)^b * r := by
  obtain ⟨b, h₁, h₂⟩ := exists_nat_pow_near ((one_le_div hx).mpr h)
    (show (1 : ℝ) < r by exact_mod_cast hr.one_lt)
  refine ⟨b, (le_div_iff₀' hx).mp h₁, ?_⟩
  rw [pow_succ] at h₂
  rw [mul_assoc]
  exact (div_lt_iff₀' hx).mp h₂

/-- Split off a common power of the filling prime before choosing the
remaining factors of the block. -/
theorem fill_cube (hs : ∀ p ∈ s, Nat.Prime p) (hr : Nat.Prime r) (hr' : r ∉ s)
    (h : ((∏ p ∈ s, p) : ℕ) ^ L ≤ Y) :
    ∃ (b : ℕ) (t : Finset ℕ), t.card = L ^ s.card ∧
      ∀ n ∈ t, 0 < n ∧ Supported (↑(insert r s) : Set ℕ) n ∧
        n ≤ r * (∏ p ∈ s, p)^L ∧
        (n : ℝ) * ↑(r ^ b) ≤ Y ∧ Y < n * (↑(r ^ b) : ℝ) * r := by
  let P := (∏ p ∈ s, p)^L
  have hp : 0 < P := pow_pos (prod_pos fun p hp => (hs p hp).pos) _
  obtain ⟨b, h₁, h₂⟩ := fill_interval (x := (P : ℝ)) hr (by positivity)
    (by simpa only [P, Nat.cast_pow] using h)
  have hbr : 0 < (r : ℝ) ^ b := pow_pos (Nat.cast_pos.mpr hr.pos) _
  have hev (e : s → ℕ) (he : e ∈ cube s L) :
      ∃ k : ℕ, ((baseProd s e : ℝ) * (r : ℝ)^b) * (r : ℝ)^k ≤ Y ∧
        Y < ((baseProd s e : ℝ) * (r : ℝ)^b) * (r : ℝ)^k * r := by
    have hpos := base_pos hs e
    exact fill_interval hr (by positivity)
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (base_le hs e he)) hbr.le).trans h₁)
  let k := fun e => if he : e ∈ cube s L then (hev e he).choose else 0
  let F := fun e => baseProd s e * r ^ k e
  have hF : Function.Injective F := by
    intro e f he
    funext p
    have ht := congrArg (fun n : ℕ => n.factorization p) he
    simpa only [F, base_exp_extra hs _ hr hr'] using ht
  refine ⟨b, (cube s L).image F, (card_image_of_injective _ hF).trans cube_card, ?_⟩
  intro n hn
  obtain ⟨e, he, rfl⟩ := mem_image.mp hn
  have h₃ : (F e : ℝ) * ↑(r ^ b) ≤ Y ∧ Y < (F e : ℝ) * ↑(r ^ b) * r := by
    have heq : (F e : ℝ) * ↑(r ^ b) = ((baseProd s e : ℝ) * (r : ℝ)^b) * (r : ℝ)^(k e) := by
      simp only [F, Nat.cast_mul, Nat.cast_pow]
      ring
    rw [heq, show k e = _ from dite_eq_left he]
    exact (hev e he).choose_spec
  refine ⟨Nat.mul_pos (base_pos hs _) (pow_pos hr.pos _), supported_mul
    (base_supported hs _ (fun _ hp => mem_insert_of_mem hp))
    (support_pow hr (mem_insert_self _ _) _), ?_, h₃⟩
  have h₄ : (F e : ℝ) * (r : ℝ)^b < ↑(r * P) * (r : ℝ)^b := by
    rw [Nat.cast_mul r P, show (r : ℝ) * P * (r : ℝ)^b = (P : ℝ) * (r : ℝ)^b * r by ring]
    exact lt_of_le_of_lt (by simpa only [Nat.cast_pow] using h₃.1) h₂
  exact Nat.cast_le.mp ((mul_lt_mul_iff_left₀ hbr).mp h₄).le

/-- A fixed base works for every exponent length and tolerance. -/
theorem mesh_base (hs : ∀ p ∈ s, Nat.Prime p) (hs' : s.Nonempty)
    (hr : Nat.Prime r) (hr' : r ∉ s) :
    ∃ D : ℕ, 1 < D ∧ Supported (↑(insert r s) : Set ℕ) D ∧ Nat.Coprime r D ∧
      2 * r * (∏ p ∈ s, p) * 2^s.card ≤ D := by
  obtain ⟨p, hp⟩ := hs'
  have hp' := hs _ hp
  let K := 2 * r * (∏ p ∈ s, p) * 2^s.card
  have hK : 0 < K := by
    have h := prod_pos (s := s) (f := id) fun p hp => (hs p hp).pos
    have := hr.pos
    unfold K
    exact Nat.mul_pos (Nat.mul_pos (by positivity) h) (by positivity)
  have hD : K < p^K := K.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp'.two_le _)
  refine ⟨p^K, lt_of_le_of_lt (show 1 ≤ K from hK) hD, support_pow hp' (mem_insert_of_mem hp) _,
    (Nat.coprime_primes hr hp').mpr (fun e => hr' (e.symm ▸ hp)) |>.pow_right _, hD.le⟩

theorem mesh_bound {D : ℕ} (hr : Nat.Prime r) (hL : 0 < L)
    (hD : 2 * r * (∏ p ∈ s, p) * 2^s.card ≤ D) :
    2 * (r * (∏ p ∈ s, p)^L) * L^s.card ≤ D^L := by
  refine le_trans ?_ (Nat.pow_le_pow_left hD L)
  rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm s.card L, pow_mul, ← mul_assoc 2 r _]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (le_self_pow₀ (by have := hr.pos; omega) hL.ne'))
    (Nat.pow_le_pow_left L.lt_two_pow_self.le _)

end BeyondBox.PowerProbability
