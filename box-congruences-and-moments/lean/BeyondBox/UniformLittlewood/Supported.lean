module

public import BeyondBox.UniformLittlewood.Base
public import Mathlib.Tactic.Linarith

/-!
# C10. Restricting denominators to the allowed prime products
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

/-- Minimum when only products of permitted primes may be used. -/
def supportedU (S : Set ℕ) (Q : ℝ) (x γ : UnitAddCircle) : ℝ :=
  ⨅ n : {k : ℕ // 0 < k ∧ (k:ℝ) ≤ Q ∧ Supported S k},
    Q / (n:ℕ) * dist ((n:ℕ) • x) γ

def supportedWorst (S : Set ℕ) (Q : ℝ) (x : UnitAddCircle) : ℝ :=
  ⨆ γ : UnitAddCircle, supportedU S Q x γ

variable {S : Set ℕ} {n : ℕ} {Q c : ℝ} {x γ : UnitAddCircle}

theorem supportedU_le (hn : 0 < n) (hnQ : (n:ℝ) ≤ Q) (hnS : Supported S n) :
    supportedU S Q x γ ≤ Q / n * dist (n • x) γ := by
  have hQ := (Nat.cast_nonneg (α := ℝ) n).trans hnQ
  let z : {k : ℕ // 0 < k ∧ (k:ℝ) ≤ Q ∧ Supported S k} := ⟨n,hn,hnQ,hnS⟩
  let f := fun m : {k : ℕ // 0 < k ∧ (k:ℝ) ≤ Q ∧ Supported S k} =>
    Q / (m:ℕ) * dist ((m:ℕ) • x) γ
  change iInf f ≤ f z
  apply ciInf_le
  refine ⟨0,?_⟩
  rintro _ ⟨i,rfl⟩
  exact mul_nonneg (div_nonneg hQ (Nat.cast_nonneg _)) dist_nonneg

theorem supportedU_lower (hQ : 1 ≤ Q) (h : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ Q →
    Supported S n → c ≤ Q/n * dist (n • x) γ) : c ≤ supportedU S Q x γ := by
  have : Nonempty {k : ℕ // 0 < k ∧ (k:ℝ) ≤ Q ∧ Supported S k} :=
    ⟨⟨1,one_pos,by simpa,supported_one⟩⟩
  exact le_ciInf fun n => h _ n.property.1 n.property.2.1 n.property.2.2

theorem dist_le_half (x y : UnitAddCircle) : dist x y ≤ 1/2 := by
  rw [dist_eq_norm]
  simpa using AddCircle.norm_le_half_period 1 (x := x-y) one_ne_zero

theorem supportedU_le_sup (hQ : 1 ≤ Q) : supportedU S Q x γ ≤ supportedWorst S Q x := by
  refine le_ciSup ⟨Q / (1:ℕ) * (1/2),?_⟩ γ
  rintro _ ⟨δ,rfl⟩
  exact (supportedU_le (n := 1) one_pos (by simpa) supported_one).trans
    (mul_le_mul_of_nonneg_left (dist_le_half _ _) (by have := zero_le_one.trans hQ; positivity))

theorem supportedWorst_le (h : ∀ γ, supportedU S Q x γ ≤ c) : supportedWorst S Q x ≤ c :=
  ciSup_le h

theorem U_le_supported (S : Set ℕ) (hQ : 1 ≤ Q) (x γ : ℝ) :
    U S Q x γ ≤ supportedU S Q x γ := by
  apply supportedU_lower hQ
  intro n hn hnQ hs
  refine (U_le hn hnQ).trans_eq ?_
  rw [weight_eq_inv hn hs,← div_eq_mul_inv,dist_eq_norm,AddCircle.coe_sub,
    ← nsmul_eq_mul,AddCircle.coe_nsmul]

theorem worst_le_supported (S : Set ℕ) (hQ : 1 ≤ Q) (x : ℝ) :
    Worst S Q x ≤ supportedWorst S Q x :=
  Worst_le fun γ => (U_le_supported S hQ x γ).trans (supportedU_le_sup hQ)

theorem supported_pow (hs : Supported S n) (i : ℕ) : Supported S (n^i) := by
  induction i with
  | zero => rw [pow_zero]; exact supported_one
  | succ i ih => rw [pow_succ]; exact supported_mul ih hs

theorem supported_prime (hp : n.Prime) (hS : n ∈ S) : Supported S n := by
  intro q hq
  obtain ⟨hqp,hd,_⟩ := Nat.mem_primeFactors.mp hq
  rwa [((Nat.dvd_prime hp).mp hd).resolve_left hqp.ne_one]

end BeyondBox.UniformLittlewood
