module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Positivity

/-!
# C10. The mixed minimum and supported integers
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

/-- All prime divisors of `n` lie in `S`. -/
def Supported (S : Set ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ∈ S

/-- The factor of `n` supported on the permitted primes. -/
def smoothPart (S : Set ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with p ∈ S, p ^ n.factorization p

/-- The mixed weight, also for infinite `S`. -/
def weight (S : Set ℕ) (n : ℕ) : ℝ := (smoothPart S n : ℝ)⁻¹

/-- The height sits outside the minimum, so the cost of a witness grows with `Q`. -/
def U (S : Set ℕ) (Q x γ : ℝ) : ℝ :=
  ⨅ n : {n : ℕ // 0 < n ∧ (n : ℝ) ≤ Q},
    Q * weight S n * ‖((↑(n : ℕ) * x - γ : ℝ) : UnitAddCircle)‖

/-- The worst target among all shifts. -/
def Worst (S : Set ℕ) (Q x : ℝ) : ℝ := ⨆ γ : ℝ, U S Q x γ

variable {S : Set ℕ} {n m : ℕ} {Q x γ c : ℝ}

theorem supported_one : Supported S 1 := by simp [Supported]

theorem supported_mul (hn : Supported S n) (hm : Supported S m) :
    Supported S (n * m) := by
  by_cases hn0 : n = 0
  · simp [hn0, Supported]
  by_cases hm0 : m = 0
  · simp [hm0, Supported]
  intro p hp
  rw [Nat.primeFactors_mul hn0 hm0, mem_union] at hp
  exact hp.elim (hn p) (hm p)

theorem smoothPart_dvd (hn : 0 < n) : smoothPart S n ∣ n := by
  exact (prod_dvd_prod_of_subset _ n.primeFactors (fun p => p ^ n.factorization p)
    (filter_subset (· ∈ S) _)).trans (Nat.prod_primeFactors_pow_factorization hn.ne').symm.dvd

theorem smoothPart_pos (hn : 0 < n) : 0 < smoothPart S n :=
  Nat.pos_of_dvd_of_pos (smoothPart_dvd hn) hn

theorem smoothPart_supported : Supported S (smoothPart S n) := by
  unfold smoothPart
  suffices h : ∀ s : Finset ℕ, (∀ q ∈ s, Nat.Prime q ∧ q ∈ S) →
      Supported S (∏ q ∈ s, q ^ n.factorization q) by
    refine h _ fun q hq => ?_
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
    exact ⟨(Nat.mem_primeFactors.mp h₁).1,h₂⟩
  intro s
  induction s using Finset.induction_on with
  | empty => simp [supported_one]
  | @insert q s hq ih =>
    intro hs
    rw [prod_insert hq]
    refine supported_mul ?_ (ih fun t ht => hs t (mem_insert_of_mem ht))
    obtain ⟨hq',hqS⟩ := hs q (mem_insert_self _ _)
    intro p hp
    obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have he := (Nat.dvd_prime hq').mp (hpp.dvd_of_dvd_pow hd)
    exact (he.resolve_left hpp.ne_one).symm ▸ hqS

theorem weight_eq_inv (hn : 0 < n) (hs : Supported S n) : weight S n = (n : ℝ)⁻¹ := by
  unfold weight smoothPart
  rw [filter_true_of_mem hs, ← Nat.prod_primeFactors_pow_factorization hn.ne']

theorem weight_nonneg : 0 ≤ weight S n := by unfold weight; positivity

theorem U_le (hn : 0 < n) (hnQ : (n : ℝ) ≤ Q) :
    U S Q x γ ≤ Q * weight S n * ‖((↑n * x - γ : ℝ) : UnitAddCircle)‖ := by
  have hQ := (Nat.cast_nonneg (α := ℝ) n).trans hnQ
  let z : {n : ℕ // 0 < n ∧ (n : ℝ) ≤ Q} := ⟨n,hn,hnQ⟩
  let f := fun y : {n : ℕ // 0 < n ∧ (n : ℝ) ≤ Q} =>
    Q * weight S y * ‖((↑(y : ℕ) * x - γ : ℝ) : UnitAddCircle)‖
  change iInf f ≤ f z
  apply ciInf_le
  refine ⟨0, ?_⟩
  rintro _ ⟨i,rfl⟩
  exact mul_nonneg (mul_nonneg hQ weight_nonneg) (norm_nonneg _)

theorem U_lower (hQ : 1 ≤ Q)
    (h : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ Q →
      c ≤ Q * weight S n * ‖((↑n * x - γ : ℝ) : UnitAddCircle)‖) :
    c ≤ U S Q x γ := by
  have : Nonempty {n : ℕ // 0 < n ∧ (n : ℝ) ≤ Q} := ⟨⟨1,one_pos, by simpa⟩⟩
  exact le_ciInf fun n => h _ n.property.1 n.property.2

theorem U_nonneg (hQ : 0 ≤ Q) : 0 ≤ U S Q x γ :=
  Real.iInf_nonneg fun _ => mul_nonneg (mul_nonneg hQ weight_nonneg) (norm_nonneg _)

theorem U_le_Worst (hQ : 1 ≤ Q) : U S Q x γ ≤ Worst S Q x := by
  refine le_ciSup ⟨Q * weight S 1 * (|1| / 2), ?_⟩ γ
  rintro _ ⟨δ,rfl⟩
  exact (U_le (n := 1) one_pos (by simpa)).trans
    (mul_le_mul_of_nonneg_left (AddCircle.norm_le_half_period 1 one_ne_zero)
      (mul_nonneg (zero_le_one.trans hQ) weight_nonneg))

theorem Worst_le (h : ∀ γ : ℝ, U S Q x γ ≤ c) : Worst S Q x ≤ c := ciSup_le h

theorem Worst_nonneg (hQ : 0 ≤ Q) : 0 ≤ Worst S Q x :=
  Real.iSup_nonneg fun _ => U_nonneg hQ

end BeyondBox.UniformLittlewood
