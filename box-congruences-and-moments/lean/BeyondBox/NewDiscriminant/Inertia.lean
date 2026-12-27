module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import BoxMoments.Geometry.Precision

/-!
# Tame root charts and discriminant charges for tuples
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BeyondBox.NewDiscriminant

section

open Finset

variable {s : ℕ} {G : Type} [Group G] [Fintype G]

/-- The single-permutation test defining admissible coefficients b. -/
structure IndexBound (ind : G → ℕ) (b : ℝ) : Prop where
  nonneg : 0 ≤ b
  cost : ∀ τ : G, 1 - 1 / (orderOf τ : ℝ) ≤ b * ind τ

/-- The ratio for the product of the orders is at most the sum of the individual ratios. -/
theorem product_ratio (L : Fin s → ℕ) (hL : ∀ i, 0 < L i) (T : Finset (Fin s)) :
    1 - 1 / ((∏ i ∈ T, L i : ℕ) : ℝ) ≤ ∑ i ∈ T, (1 - 1 / (L i : ℝ)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have hx (x y : ℝ) : 1 / (x*y) = 1 / x * (1 / y) := by rw [div_mul_div_comm,one_mul]
    rw [prod_insert hi,sum_insert hi,Nat.cast_mul,hx]
    have a : 1 ≤ (L i : ℝ) := by exact_mod_cast hL i
    have c : 1 ≤ ((∏ j ∈ T, L j : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < ∏ j ∈ T, L j from prod_pos fun j _ => hL j)
    have ha : 0 ≤ 1 - 1 / (L i : ℝ) := sub_nonneg.mpr ((div_le_iff₀ (zero_lt_one.trans_le a)).mpr (by simpa using a))
    have hc : 0 ≤ 1 - 1 / ((∏ j ∈ T, L j : ℕ) : ℝ) :=
      sub_nonneg.mpr ((div_le_iff₀ (zero_lt_one.trans_le c)).mpr (by simpa using c))
    linarith only [mul_nonneg ha hc,ih]

/-- A multiple of all specialised orders kills the whole inertia tuple.
No coprimality of the separate orders is needed. -/
theorem order_le_product (σ : Fin s → G) {u : ℕ} (hu : 0 < u) :
    orderOf σ ≤ u * ∏ j, orderOf (σ j ^ u) := by
  apply Nat.le_of_dvd (mul_pos hu (prod_pos fun _ _ => orderOf_pos _))
  rw [orderOf_dvd_iff_pow_eq_one,pow_mul]
  funext j
  rw [Pi.pow_apply,Pi.pow_apply,Pi.one_apply,← orderOf_dvd_iff_pow_eq_one]
  exact dvd_prod_of_mem _ (mem_univ j)

variable {ind : G → ℕ} {b : ℝ}

/-- Local comparison in the tame chart where the section has contact u. -/
theorem IndexBound.tuple (h : IndexBound ind b) (σ : Fin s → G) {u : ℕ} (hu : 0 < u) :
    1 ≤ (u : ℝ) / orderOf σ + b * ∑ j, (ind (σ j ^ u) : ℝ) := by
  let L (j : Fin s) := orderOf (σ j ^ u)
  have hp : 0 < (orderOf σ : ℝ) := by exact_mod_cast orderOf_pos σ
  have hL : ∀ j, 0 < L j := fun _ => orderOf_pos _
  have hprod : 0 < ((∏ j, L j : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < ∏ j, L j from prod_pos fun j _ => hL j)
  have hu' : 1 / ((∏ j, L j : ℕ) : ℝ) ≤ (u : ℝ) / orderOf σ := by
    rw [div_le_div_iff₀ hprod hp,one_mul]
    exact_mod_cast order_le_product σ hu
  rw [← sub_le_iff_le_add', mul_sum]
  exact (sub_le_sub_left hu' _).trans ((product_ratio L hL univ).trans
    (sum_le_sum fun j _ => h.cost _))

/-- Choosing one site gives the ramification charge for the common-field variant.
Choosing none sums the tame different contributions of all sites. -/
def charge (i : Option (Fin s)) (b : ℝ) (v : Fin s → ℝ) : ℝ :=
  match i with
  | none => b * ∑ j, v j
  | some j => v j

theorem charge_nonneg (i : Option (Fin s)) (hb : 0 ≤ b) {v : Fin s → ℝ}
    (hv : ∀ j, 0 ≤ v j) : 0 ≤ charge i b v := by
  cases i with
  | none => exact mul_nonneg hb (sum_nonneg fun j _ => hv j)
  | some j => exact hv j

theorem IndexBound.local_charge (h : IndexBound ind b) (σ : Fin s → G)
    {u : ℕ} (hu : 0 < u) (i : Option (Fin s)) {v : Fin s → ℕ}
    (hdiff : ∀ j, v j = ind (σ j ^ u))
    (hshared : ∀ t, i = some t → ∀ j, v j = v t) :
    1 ≤ (u : ℝ) / orderOf σ + charge i b (fun j => v j) := by
  have hsum : 1 ≤ (u : ℝ) / orderOf σ + b * ∑ j, (v j : ℝ) := by
    simp_rw [hdiff]
    exact h.tuple σ hu
  cases i with
  | none => exact hsum
  | some t =>
    change 1 ≤ (u : ℝ) / orderOf σ + (v t : ℝ)
    by_cases ht : v t = 0
    · simp [hshared t rfl,ht] at hsum
      simpa [ht] using hsum
    · have hv : 1 ≤ (v t : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
      exact hv.trans (le_add_of_nonneg_left (by positivity))

end

section

open Finset BoxMoments

variable {s : ℕ} {G : Type} [Group G] {ind : G → ℕ} {σ : Fin s → G}
  {u : ℕ} {v : Fin s → ℕ}

/-- Tame local degrees at the primes over p. Above one prime there are
f cycles of length e on the embeddings, and the different has order e - 1. -/
structure TameDegrees (exponent index : ℕ) where
  size : ℕ
  e : Fin size → ℕ
  f : Fin size → ℕ
  positive : ∀ i, 0 < e i
  orbits : index = (∑ i, f i * e i) - ∑ i, f i
  norm : exponent = ∑ i, f i * (e i - 1)

theorem TameDegrees.value {exponent index : ℕ} (D : TameDegrees exponent index) :
    exponent = index := by
  have he : (∑ i, D.f i * (D.e i - 1)) + (∑ i, D.f i) = ∑ i, D.f i * D.e i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hp : 1 ≤ D.e i := D.positive i
    have ht := congrArg (D.f i * ·) (Nat.sub_add_cancel hp)
    simpa only [mul_add,mul_one] using ht
  refine D.norm.trans (Eq.trans ?_ D.orbits.symm)
  rw [← he,Nat.add_sub_cancel]

/-- A local root chart after strict henselisation. One generator acts on a
uniformizer root and fixes a unit root. The sheet action is read in a common
trivialization. Tame different exponents and this chart are geometric inputs. -/
structure RootChart (ind : G → ℕ) (σ : Fin s → G) (u : ℕ) (v : Fin s → ℕ) where
  H : Type
  [roots : Group H]
  K : Type
  [field : Field K]
  scalar : H →* Kˣ
  sheets : H →* (Fin s → G)
  ξ : H
  geometric : sheets ξ = σ
  t : Kˣ
  unit : Kˣ
  gen : Kˣ →* Kˣ
  action : gen t = scalar ξ * t
  fixed : gen unit = unit
  inertia : Fin s → G
  split : ∀ a, gen (unit * t ^ u) = scalar a * (unit * t ^ u) → sheets a = inertia
  different : ∀ j, TameDegrees (v j) (ind (inertia j))

attribute [instance] RootChart.roots RootChart.field

/-- The contact order powers the geometric inertia generator. -/
theorem RootChart.power (C : RootChart ind σ u v) : ∀ j, v j = ind (σ j ^ u) := by
  have hs : C.sheets (C.ξ ^ u) = C.inertia := by
    apply C.split
    rw [map_mul,C.fixed,map_pow,C.action,mul_pow,map_pow]
    ac_rfl
  rw [map_pow,C.geometric] at hs
  intro j
  rw [(C.different j).value,← hs,Pi.pow_apply]

/-- Arbitrary finite sets of primes contribute no more than the full log discriminant. -/
theorem partial_discriminant {d : ℕ} (hd : 0 < d) (T : Finset ℕ) :
    (∑ p ∈ T, (d.factorization p : ℝ) * Real.log p) ≤ Real.log d := by
  rw [Geometry.log_factors hd hd (dvd_refl d)]
  have h : (∑ p ∈ T, (d.factorization p : ℝ) * Real.log p) =
      ∑ p ∈ T ∩ d.primeFactors, (d.factorization p : ℝ) * Real.log p := by
    symm
    refine sum_subset inter_subset_left fun p hp hout => ?_
    have hpf : p ∉ d.primeFactors := fun hf => hout (mem_inter.mpr ⟨hp,hf⟩)
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,not_not] at hpf
    rw [hpf,Nat.cast_zero,zero_mul]
  rw [h]
  refine sum_le_sum_of_subset_of_nonneg inter_subset_right fun p hp _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le

variable {b : ℝ}

theorem sum_charge (i : Option (Fin s)) (hb : 0 ≤ b) {d : Fin s → ℕ}
    (hd : ∀ j, 0 < d j) (T : Finset ℕ) :
    (∑ p ∈ T, charge i b (fun j => (d j).factorization p) * Real.log p) ≤
      charge i b (fun j => Real.log (d j)) := by
  cases i with
  | some j => exact partial_discriminant (hd j) T
  | none =>
    simp only [charge,mul_assoc,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ hb
    simp_rw [sum_mul]
    rw [sum_comm]
    exact sum_le_sum fun j _ => partial_discriminant (hd j) T

end

end BeyondBox.NewDiscriminant
