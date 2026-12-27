module

public import BeyondBox.MovingSupports.Determinant
public import BeyondBox.MovingSupports.Draws
public import BeyondBox.MovingSupports.Window

/-!
# The repeated-class logarithmic score
-/

@[expose] public section


noncomputable section

open Finset Real Matrix
open scoped Classical BigOperators

namespace BeyondBox.MovingSupports

variable {A I : Type}

def score (P : Finset ℕ) (S T : Finset I) (R : ℕ → A → A → Prop) (t : I → A) :=
  ∑ p ∈ P, ((marked S T (R p) t).card : ℝ) * log p

/-- Even singular samples have bounded cost, because the relation skips
exact duplicate points and therefore each pair has bounded prime support. -/
theorem score_crude {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (S T : Finset I)
    (R : ℕ → A → A → Prop) (t : I → A) {B : ℝ}
    (hb : ∀ x y, (∑ p ∈ P, bit (R p x y) * log p) ≤ B) :
    score P S T R t ≤ S.card * (T.card * B) := by
  calc
    _ ≤ ∑ p ∈ P, (∑ i ∈ S, ∑ j ∈ T, bit (R p (t i) (t j))) * log p := by
      refine sum_le_sum fun p h ↦ mul_le_mul_of_nonneg_right
        (marked_pair_bound _ _ _ _) (log_nonneg ?_)
      exact_mod_cast (hp p h).one_le
    _ = ∑ i ∈ S, ∑ j ∈ T, ∑ p ∈ P, bit (R p (t i) (t j)) * log p := by
      simp_rw [sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ _i ∈ S, ∑ _j ∈ T, B := sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ hb _ _
    _ = _ := by simp [nsmul_eq_mul]

variable [Fintype I] [DecidableEq I]

/-- Repetitions in the first block can all be subtracted simultaneously
against the untouched second block. -/
theorem score_det {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (S T : Finset I) (hst : Disjoint S T) (R : ℕ → A → A → Prop)
    (v : A → I → ℤ)
    (hcong : ∀ p ∈ P, ∀ x y, R p x y →
      ∃ (c : ℤ) (w : I → ℤ), v x + c • v y = (p : ℤ) • w)
    (t : I → A) (hn : (Matrix.of fun i ↦ v (t i)).det ≠ 0) :
    score P S T R t ≤ log |((Matrix.of fun i ↦ v (t i)).det : ℝ)| := by
  refine log_cost P (fun p ↦ (marked S T (R p) t).card) hn hp ?_
  intro p h
  refine repeated_dvd _ _ _ fun i hi ↦ ?_
  obtain ⟨_,j,hj,he⟩ := mem_filter.mp hi
  exact ⟨j,fun hj' ↦ disjoint_left.mp hst (mem_filter.mp hj').1 hj,
    hcong p h _ _ he⟩

variable [Fintype A] [Nonempty A]

theorem score_average_upper {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (S T : Finset I) (hst : Disjoint S T) (R : ℕ → A → A → Prop)
    {B H δ : ℝ} (hb : ∀ x y, (∑ p ∈ P, bit (R p x y) * log p) ≤ B)
    (hB : 0 ≤ B) (hH : 1 ≤ H) (hδ : 0 ≤ δ) (v : A → I → ℤ)
    (hv : SparseRows v δ) (hsize : ∀ x i, |(v x i : ℝ)| ≤ H)
    (hcong : ∀ p ∈ P, ∀ x y, R p x y →
      ∃ (c : ℤ) (w : I → ℤ), v x + c • v y = (p : ℤ) • w) :
    (𝔼 t : I → A, score P S T R t) ≤
      log (Fintype.card (Equiv.Perm I)) + Fintype.card I * log H +
        (Fintype.card I * δ) * (S.card * (T.card * B)) := by
  let C := log (Fintype.card (Equiv.Perm I)) + Fintype.card I * log H
  let D := S.card * (T.card * B)
  have hC : 0 ≤ C := add_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos))
    (mul_nonneg (by positivity) (log_nonneg hH))
  have hD : 0 ≤ D := by unfold D; positivity
  let M (t : I → A) : Matrix I I ℤ := Matrix.of fun i ↦ v (t i)
  have h (t : I → A) : score P S T R t ≤ C + bit ((M t).det = 0) * D := by
    by_cases h0 : (M t).det = 0
    · rw [bit_of h0,one_mul]
      exact (score_crude hp S T R t hb).trans (le_add_of_nonneg_left hC)
    rw [bit_of_not h0,zero_mul,add_zero]
    have he := det_bound (M t) (fun i j ↦ hsize (t i) j)
    have h' := log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr h0)) he
    rw [log_mul (by positivity) (by have : 0 < H := zero_lt_one.trans_le hH; positivity),
      log_pow] at h'
    exact (score_det hp S T hst R v hcong t h0).trans h'
  refine (expect_le_expect (fun t _ ↦ h t)).trans ?_
  rw [expect_add_distrib, Fintype.expect_const,← expect_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (singular_mass hδ hv) hD) C

end BeyondBox.MovingSupports

end

/-!
## The lower repeated-class moment and the choice of auxiliary degree
-/


noncomputable section

open Finset Real
open scoped Classical BigOperators

namespace BeyondBox.MovingSupports

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]

def heavyMass (P : Finset ℕ) (R : ℕ → A → A → Prop) (K : ℝ) :=
  ∑ p ∈ P, weight p * (𝔼 x, bit (large (R p) (1/(2*K*p)) x))

theorem score_average_lower {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (S T : Finset I) (hst : Disjoint S T) (R : ℕ → A → A → Prop)
    {K : ℝ} (hK : 0 < K) (hs : ∀ p ∈ P, (T.card : ℝ) ≤ 2*K*p) :
    (S.card * (T.card : ℝ) / (4*K)) * heavyMass P R K ≤
      𝔼 t : I → A, score P S T R t := by
  unfold heavyMass score
  rw [mul_sum,expect_sum_comm]
  refine sum_le_sum fun p h ↦ ?_
  have h0 : 0 < (p : ℝ) := by exact_mod_cast (hp p h).pos
  have ht : T.card * (1/(2*K*p)) ≤ (1:ℝ) := by
    rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact hs p h
  have hh := marked_lower S T hst (R p) (by positivity) ht
  have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast (hp p h).one_le)
  rw [← expect_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh hl)
  unfold weight
  ring

/-- The degree is fixed before the sequence index is increased.
There are two blocks, each of size n squared. -/
theorem choose_degree {K C ε : ℝ} (hK : 0 < K) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ 4*K*(1 + C*(6*(n : ℝ)+1)) < ε*n^2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1:ℝ) (4*K*(1+7*C)/ε))
  obtain ⟨hn',hn''⟩ := max_lt_iff.mp hn
  have h0 := zero_lt_one.trans hn'
  refine ⟨n,by exact_mod_cast h0,?_⟩
  calc
    _ ≤ 4*K*((1+7*C)*n) := by gcongr; nlinarith
    _ = 4*K*(1+7*C)*n := by ring
    _ < ε*n*n := mul_lt_mul_of_pos_right ((div_lt_iff₀' hε).mp hn'') h0
    _ = _ := by ring

abbrev Block (n : ℕ) := Fin n × Fin n
abbrev Index (n : ℕ) := Block n ⊕ Block n
def first (n : ℕ) : Finset (Index n) := univ.image Sum.inl
def second (n : ℕ) : Finset (Index n) := univ.image Sum.inr

theorem disjoint_blocks (n : ℕ) : Disjoint (first n) (second n) := by
  rw [disjoint_left]
  rintro (i | i) hi hj <;> simp [first,second] at *

@[simp] theorem card_first (n : ℕ) : (first n).card = n^2 := by
  rw [first,card_image_of_injective _ Sum.inl_injective,card_univ]
  simp [Block,sq]

@[simp] theorem card_second (n : ℕ) : (second n).card = n^2 := by
  rw [second,card_image_of_injective _ Sum.inr_injective,card_univ]
  simp [Block,sq]

theorem card_index (n : ℕ) : Fintype.card (Index n) = 2*n^2 := by
  simp [Index,Block,sq,two_mul]

def tolerance (n : ℕ) : ℝ := 1 / (2 * ((n:ℝ)^2)^2)

end BeyondBox.MovingSupports

end

/-!
## The heavy-class estimate with explicit finite parameters
-/


noncomputable section

open Finset Real
open scoped Classical BigOperators

namespace BeyondBox.MovingSupports

variable {A : Type} [Fintype A] [Nonempty A]

private theorem normalize {n C U B W : ℝ} (hn : 1 ≤ n) (hl : 0 ≤ U)
    (hb : B ≤ U) (h : W ≤ B + 2*n^2*(3*n*C*U) +
      (2*n^2 * (1 / (2*(n^2)^2))) * (n^2 * (n^2*(C*U)))) :
    W ≤ n^2 * (1+C*(6*n+1)) * U := by
  have h0 : 0 < n := zero_lt_one.trans_le hn
  have he : (2*n^2 * (1 / (2*(n^2)^2))) * (n^2 * (n^2*(C*U))) = n^2*C*U := by
    field_simp
  rw [he] at h
  linarith [mul_le_mul_of_nonneg_right (show 1 ≤ n^2 from one_le_pow₀ hn) hl]

/-- Given a fixed auxiliary degree and generic bivariate rows, the
weighted mass of heavy classes is bounded by an arbitrary multiple of
the logarithmic scale. All prime, degree and height conditions are finite. -/
theorem heavy_bound {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {K X C ε : ℝ} (hK : 0 < K) (hX : 1 < X) (hC : 0 ≤ C)
    {n : ℕ} (hn : 0 < n) (hchoice : 4*K*(1+C*(6*(n:ℝ)+1)) < ε*n^2)
    (hs : ∀ p ∈ P, (n:ℝ)^2 ≤ 2*K*p)
    (hf : log (Fintype.card (Equiv.Perm (Index n))) ≤ log X)
    (R : ℕ → A → A → Prop)
    (hb : ∀ x y, (∑ p ∈ P, bit (R p x y) * log p) ≤ C*log X)
    (v : A → Index n → ℤ) (hv : SparseRows v (tolerance n))
    (hsize : ∀ x i, |(v x i : ℝ)| ≤ X ^ (3*(n:ℝ)*C))
    (hcong : ∀ p ∈ P, ∀ x y, R p x y →
      ∃ (c : ℤ) (w : Index n → ℤ), v x + c • v y = (p : ℤ) • w) :
    heavyMass P R K < ε * log X := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl := log_pos hX
  have h0 : 0 < X := zero_lt_one.trans hX
  have hu := score_average_upper hp _ _ (disjoint_blocks n) R hb
    (mul_nonneg hC hl.le) (one_le_rpow hX.le (by positivity))
    (show 0 ≤ tolerance n by unfold tolerance; positivity) v hv hsize hcong
  have hd := score_average_lower hp _ _ (disjoint_blocks n) R hK
    (fun p h ↦ by simpa using hs p h)
  have h := hd.trans hu
  rw [log_rpow h0,card_index,card_first,card_second,tolerance] at h
  push_cast at h
  have hnorm := normalize hn' hl.le hf h
  have hm : 0 < (n:ℝ)^2 * n^2 / (4*K) := by positivity
  apply lt_of_mul_lt_mul_left _ hm.le
  refine hnorm.trans_lt ?_
  calc
    _ < (n:ℝ)^2 * (ε*n^2 / (4*K)) * log X := by
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
        ((lt_div_iff₀' (by positivity)).mpr hchoice) (by positivity)) hl
    _ = _ := by ring

end BeyondBox.MovingSupports

end
