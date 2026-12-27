module

public import BeyondBox.FieldParameters.Rates

/-!
# Unsigned parameters and signed primitive representatives
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open Filter

/-- Parameters range over the unbranched open. The vector type includes
nonprimitive vectors, which occur in the lattice discrepancies. -/
structure Parameters (τ ν : Type*) where
  degree : ℝ
  bad : ℕ
  H : τ → ℝ
  disc : τ → ℝ
  K : τ → ℕ
  short : ℝ → Finset τ
  admissible : ℝ → Finset τ
  repr : ν → τ
  signedBox : ℝ → Finset ν
  content : ν → ℕ
  delta : ν → ℝ
  Q : ν → ℕ → ℝ
  pos : ∀ t, 0 < K t
  mem_short : ∀ T, 1 ≤ T → ∀ t, t ∈ short T ↔ H t ≤ P T
  mem_admissible : ∀ T, 1 ≤ T → ∀ t, t ∈ admissible T ↔ disc t ≤ T ^ degree
  maps : ∀ T, 1 ≤ T → ∀ v ∈ signedBox T, repr v ∈ short T
  signs : ∀ T, 1 ≤ T → ∀ t ∈ short T,
    ((signedBox T).filter fun v ↦ repr v = t).card = 2
  full : ∀ T, 1 ≤ T → ∀ v ∈ signedBox T, 0 < Q v (K (repr v)) ∧
    delta v = disc (repr v) * Q v (K (repr v))
  growth : ∃ r : ℝ, 1 ≤ r ∧ ∀ᶠ T : ℝ in atTop, ∀ t ∈ short T, (K t : ℝ) ≤ T ^ r

namespace Parameters
variable {τ ν : Type*} (A : Parameters τ ν) {T : ℝ}

def high (T : ℝ) := (A.admissible T).filter fun t ↦ P T < A.H t
def large (T : ℝ) := (A.short T).filter fun t ↦ L T < A.K t
def below (T : ℝ) := (A.short T).filter fun t ↦ t ∈ A.admissible T

def value (T : ℝ) (v : ν) (k : ℕ) : ℝ :=
  if A.delta v ≤ T ^ A.degree * A.Q v k then 1 else 0

def latticeTest (T : ℝ) (v : ν) : ℕ → ℕ → ℝ :=
  test A.bad (A.K (A.repr v)) (A.value T v)

def tally (T : ℝ) : ℝ :=
  ∑ v ∈ A.signedBox T, signed (L T) (A.latticeTest T v)

theorem two_signs (hT : 1 ≤ T) (f : τ → ℝ) :
    (∑ v ∈ A.signedBox T, f (A.repr v)) = 2 * ∑ t ∈ A.short T, f t := by
  calc
    _ = ∑ v ∈ A.signedBox T, ∑ t ∈ A.short T, if A.repr v = t then f t else 0 := by
      refine sum_congr rfl fun v hv ↦ ?_
      rw [sum_ite_eq_of_mem _ _ _ (A.maps T hT _ hv)]
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun t ht ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, A.signs T hT t ht]
      norm_num

theorem true_value (hT : 1 ≤ T) (v : ν) (hv : v ∈ A.signedBox T) :
    A.value T v (A.K (A.repr v)) = if A.repr v ∈ A.admissible T then 1 else 0 := by
  obtain ⟨hp, he⟩ := A.full T hT v hv
  simp only [value, he, mul_le_mul_iff_left₀ hp, A.mem_admissible T hT]

theorem below_count (hT : 1 ≤ T) :
    (∑ v ∈ A.signedBox T, A.value T v (A.K (A.repr v))) = 2 * (A.below T).card := by
  rw [sum_congr rfl (A.true_value hT), A.two_signs hT
    (fun t ↦ if t ∈ A.admissible T then 1 else 0)]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, below]

theorem split_height (hT : 1 ≤ T) :
    ((A.admissible T).card : ℝ) = (A.below T).card + ((A.high T).card : ℝ) := by
  have he : A.below T = (A.admissible T).filter (fun t ↦ ¬ P T < A.H t) := by
    ext t
    simp only [below, mem_filter, A.mem_short T hT, not_lt, and_comm]
  rw [he, high, add_comm]
  exact_mod_cast (card_filter_add_card_filter_not (s := A.admissible T) (fun t ↦ P T < A.H t)).symm

theorem tally_discrepancy (hT : 1 ≤ T) {M : ℝ}
    (ht : ∀ t ∈ A.short T, ((A.K t).divisors.card : ℝ) ^ 2 + 1 ≤ M) :
    |A.tally T - 2 * (A.below T).card| ≤ 2 * ((A.large T).card : ℝ) * M := by
  rw [tally, ← A.below_count hT, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let f := fun t ↦ if L T < A.K t then M else 0
  calc
    _ ≤ ∑ v ∈ A.signedBox T, f (A.repr v) := by
      refine sum_le_sum fun v hv ↦ ?_
      have hk := A.pos (A.repr v)
      unfold latticeTest f
      split
      · have hb (k : ℕ) : |A.value T v k| ≤ 1 := by unfold value; split <;> norm_num
        refine (abs_sub_le _ 0 _).trans ?_
        rw [sub_zero, zero_sub, abs_neg]
        have hu := signed_bound A.bad (L T) hk zero_le_one (fun k _ ↦ hb k)
        rw [mul_one] at hu
        exact (add_le_add hu (hb _)).trans (ht _ (A.maps T hT _ hv))
      · rename_i h
        rw [signed_exact A.bad hk (le_of_not_gt h), sub_self, abs_zero]
    _ = _ := by
      rw [A.two_signs hT f]
      unfold f
      rw [← sum_filter, sum_const, nsmul_eq_mul, large, mul_assoc]

end Parameters

end BeyondBox.FieldParameters

/-! ## Height and excess removal, including the cost of oversieved parameters -/

namespace BeyondBox.FieldParameters

open Filter

variable {τ ν : Type*} {θ T : ℝ}

/-- The two estimates furnished by the preceding height-tail argument. -/
structure Cutoff (A : Parameters τ ν) (θ : ℝ) : Prop where
  height : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ((A.high T).card : ℝ) ≤ C * error θ T
  excess : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
    ((A.large T).card : ℝ) ≤ C * T ^ (2 + 2 * δ - α + ε)

theorem large_rate (hθ : 0 ≤ θ) (hT : 1 ≤ T) :
    T ^ (2 + 2 * δ - α + δ) * T ^ δ ≤ error θ T := by
  rw [← Real.rpow_add (zero_lt_one.trans_le hT)]
  exact Real.rpow_le_rpow_of_exponent_le hT (by unfold α δ σ; linarith)

theorem parameter_divisor (A : Parameters τ ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ t ∈ A.short T,
      ((A.K t).divisors.card : ℝ) ^ 2 + 1 ≤ C * T ^ δ := by
  obtain ⟨r, hr, he⟩ := A.growth
  have hr' := zero_lt_one.trans_le hr
  have hd : 0 < δ := by norm_num [δ]
  have hε : 0 < δ / r := by positivity
  obtain ⟨C, hc, h⟩ := divisor_square hε ((div_le_iff₀ hr').mpr (by unfold δ; linarith))
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [he, eventually_ge_atTop (1:ℝ)] with T hT h1
  intro t ht
  rw [add_mul, one_mul]
  refine add_le_add ((h _ (A.pos t)).trans ?_) (Real.one_le_rpow h1 hd.le)
  apply mul_le_mul_of_nonneg_left _ hc
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (hT _ ht) hε.le).trans_eq ?_
  rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hr'.ne']

variable {A : Parameters τ ν}

theorem oversieving (hθ : 0 ≤ θ) (C : Cutoff A θ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ T : ℝ in atTop,
      |A.tally T - 2 * (A.below T).card| ≤ M * error θ T := by
  obtain ⟨D, hd, h⟩ := C.excess δ (by norm_num [δ])
  obtain ⟨E, he, h'⟩ := parameter_divisor A
  refine ⟨2 * D * E, by positivity, ?_⟩
  filter_upwards [h, h', eventually_ge_atTop (1:ℝ)] with T hT hT' h1
  refine (A.tally_discrepancy h1 hT').trans ?_
  calc
    _ ≤ 2 * (D * T ^ (2 + 2 * δ - α + δ)) * (E * T ^ δ) := by gcongr
    _ = 2 * D * E * (T ^ (2 + 2 * δ - α + δ) * T ^ δ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (large_rate hθ h1) (by positivity)

theorem omitted_parameters (hθ : 0 ≤ θ) (C : Cutoff A θ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ T : ℝ in atTop,
      |A.tally T - 2 * (A.admissible T).card| ≤ M * error θ T := by
  obtain ⟨D, hd, h⟩ := C.height
  obtain ⟨E, he, h'⟩ := oversieving hθ C
  refine ⟨E + 2*D, by positivity, ?_⟩
  filter_upwards [h, h', eventually_ge_atTop (1:ℝ)] with T hT hT' h1
  rw [abs_le] at hT' ⊢
  rw [A.split_height h1]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (A.high T).card]

/-- Counting short parameters with K above the excess cutoff costs no
more than the target error even before any discriminant restriction. -/
theorem count_large (hθ : 0 ≤ θ) (C : Cutoff A θ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ T : ℝ in atTop, ((A.large T).card : ℝ) ≤ M * error θ T := by
  obtain ⟨D, hd, h⟩ := C.excess δ (by norm_num [δ])
  refine ⟨D, hd, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with T hT h1
  exact hT.trans <| mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h1 (by unfold α δ σ; linarith)) hd

end BeyondBox.FieldParameters
