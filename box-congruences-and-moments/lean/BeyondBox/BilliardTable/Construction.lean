module

public import BeyondBox.BilliardTable.Coverage
public import BeyondBox.BilliardTable.Bridge

/-!
# Balanced products and coprime pairs at all sufficiently large scales
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

def coefficient (C A : ℝ) := exp (-1) / (32 * (1+C) * 100^2 * A)

def constant (C A T ξ K : ℝ) := coefficient C A * (ξ / (2*T))^2 / K

theorem coefficient_pos {C A : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A) : 0 < coefficient C A := by
  have : 0 < A := by linarith
  have : 0 < C := by linarith
  unfold coefficient
  positivity

theorem constant_pos {C A T ξ K : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A)
    (hT : 0 < T) (hξ : 0 < ξ) (hK : 0 < K) : 0 < constant C A T ξ K := by
  have := coefficient_pos hC hA
  unfold constant
  positivity

variable {C A T ξ K : ℝ} {m i : ℕ}

theorem normalize_lower (hC : 1 ≤ C) (hA : 1 ≤ A) (hi : 0 < log (X i)) :
    price i (target C m) * (exp (-1) / 2 * growth m * (decay m / (2*A))) =
    coefficient C A * ((2:ℝ)^m / log (X i))^2 * (X i * (2 ^ (-c*m : ℝ) * decay m)) := by
  have hp : 0 < A := by linarith
  have hq : 0 < C := by linarith
  rw [growth_eq]
  unfold price target coefficient
  field_simp
  ring

theorem scaled_lower (hC : 1 ≤ C) (hA : 1 ≤ A) (hT : 0 < T) (hξ : 0 < ξ) (hK : 0 < K)
    (hi : 0 < log (X i)) (hmax : ξ * log (X i) < binScale T (m+1))
    (hd : density i ≤ K * (2 ^ (-c*m : ℝ) * decay m))
    {s : Finset (Counts m)} (hs : decay m / (2*A) ≤ ∑ n ∈ s, weight n) :
    constant C A T ξ K * (X i * density i) ≤
    price i (target C m) * (exp (-1) / 2 * growth m * ∑ n ∈ s, weight n) := by
  have ht : 0 < target C m := by unfold target; exact div_pos (by positivity) (by linarith)
  have hg : 0 < growth m := by unfold growth; positivity
  have hx := X_pos i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ exp (-1) / 2 * growth m))
    (price_nonneg i ht.le))
  rw [normalize_lower hC hA hi]
  have hm : ξ / (2 * T) ≤ (2:ℝ)^m / log (X i) := by
    rw [div_le_div_iff₀ (by positivity) hi]
    rw [binScale_succ, binScale] at hmax
    linarith
  have hc := coefficient_pos hC hA
  have hw := decay_pos m
  calc
    _ ≤ constant C A T ξ K * (X i * (K * (2 ^ (-c*m : ℝ) * decay m))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hx.le)
        (constant_pos hC hA hT hξ hK).le
    _ = coefficient C A * (ξ / (2*T))^2 * (X i * (2 ^ (-c*m : ℝ) * decay m)) := by
      unfold constant
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2) hc.le) (by positivity)

theorem wide_cut (hT : Wide T) (hC : 1 ≤ C)
    (hsmall : ξ ≤ 1 / (12 * heightConstant C)) (hi : 3000 ≤ log (X i))
    (hscale : binScale T m ≤ ξ * log (X i)) :
    Scale i (exp (binScale T (m+1))) ∧
    heightConstant C * binScale T m ≤ log (X i) / 6 := by
  have hk : 1 ≤ heightConstant C := by unfold heightConstant; linarith
  have h₁ := (le_div_iff₀ (by linarith : 0 < 12 * heightConstant C)).mp hsmall
  have h₂ := mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ log (X i))
  have h₃ := mul_le_mul_of_nonneg_left hscale (by linarith : 0 ≤ heightConstant C)
  refine ⟨⟨hi, exp_lt_exp.mpr ?_⟩,by linarith⟩
  rw [binScale_succ]
  have ht := (binScale_pos (by linarith [hT.large] : 0 < T) m).le
  linarith [mul_le_mul_of_nonneg_right hk ht]

end BeyondBox.BilliardTable

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

theorem construct (mt : Mertens) {T C A ξ K : ℝ} (hT : Wide T) (hC : 1 ≤ C)
    (b : Ballot A) (hξ : 0 < ξ) (hsmall : ξ ≤ 1 / (12 * heightConstant C))
    (hK : 0 < K) {i m : ℕ} (hi : 3000 ≤ log (X i)) (hip : 2 ≤ i)
    (hscale : binScale T m ≤ ξ * log (X i))
    (hmax : ξ * log (X i) < binScale T (m+1))
    (hd : density i ≤ K * (2 ^ (-c*m : ℝ) * decay m))
    {s : Finset (Counts m)} (hs : ∀ n ∈ s, Excursion C n)
    (hwt : decay m / (2*A) ≤ ∑ n ∈ s, weight n) :
    Nonempty (Table i T (heightConstant C) (prefixConstant T C A) ξ
      (constant C A T ξ K ^ 2)) := by
  let P := bins mt hT.large m
  let S := pool P s ∅ C
  have hA : 0 < A := zero_lt_one.trans_le b.large
  have ht : 0 < T := by linarith [hT.large]
  have hp : 0 < ∑ n ∈ s, weight n := (div_pos (decay_pos _) (by positivity)).trans_le hwt
  have he : S.Nonempty := by
    have hg : 0 < growth m := by unfold growth; positivity
    have hh : 0 < mass S := lt_of_lt_of_le (by positivity)
      (pool_lower mt hT hC hs (F := ∅) (by intro j; simp))
    by_contra! h
    simp [h,mass] at hh
  have hc : ∀ a ∈ S, Class P C a := fun _ ha => (pool_class hs ha).1
  have sel (a : ℕ) : ∃ D, a ∈ S → Selection a D ∧ target C m ≤ (D.card : ℝ) := by
    by_cases h : a ∈ S
    · obtain ⟨D,hh⟩ := (hc _ h).2.2.2
      exact ⟨D,fun _ => hh⟩
    exact ⟨∅,fun h' => False.elim (h h')⟩
  choose D hD using sel
  have hD₁ (a : ℕ) (ha : a ∈ S) := (hD a ha).1
  obtain ⟨hz,hz'⟩ := wide_cut hT hC hsmall hi hscale
  have hsmall' (a : ℕ) (ha : a ∈ S) := make_small mt hT hC (hc a ha) hz'
  obtain ⟨pr⟩ := supply mt b hT hC he hc hD₁ hsmall' hz
  refine ⟨⟨blocks i S D, m, hscale, hmax, ?_, ?_, pr⟩⟩
  · intro n hn
    obtain ⟨a,ha,hn⟩ := mem_biUnion.mp hn
    exact (pieces_spec (hsmall' a ha) hz (hD₁ a ha) hn).1
  have ht' : 0 ≤ target C m := div_nonneg (by positivity) (by linarith)
  have hprice := pair_lower mt hz ht' hsmall' hD₁ (fun a ha => (hD a ha).2)
  have hh := scaled_lower hC b.large ht hξ hK (by linarith : 0 < log (X i)) hmax hd hwt
  have hn := mul_nonneg (constant_pos hC b.large ht hξ hK).le
    (mul_nonneg (X_pos i).le (density_pos hip).le)
  rw [← mul_pow]
  refine (pow_le_pow_left₀ hn hh 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (pool_pair mt hT hC hs) (sq_nonneg _)).trans hprice

theorem last_bin {T x : ℝ} (ht : 0 < T) (hx : T ≤ x) :
    ∃ m : ℕ, binScale T m ≤ x ∧ x < binScale T (m+1) := by
  have he : ∃ m : ℕ, x < binScale T m := by
    obtain ⟨k,hk⟩ := (X_tendsto.eventually (eventually_gt_atTop (x/T))).exists
    exact ⟨k, by rw [binScale,mul_comm]; exact (div_lt_iff₀ ht).mp hk⟩
  have h₀ : Nat.find he ≠ 0 := by
    intro h
    have hi := Nat.find_spec he
    rw [h] at hi
    simp [binScale] at hi
    exact hi.not_ge hx
  refine ⟨Nat.find he - 1, le_of_not_gt (Nat.find_min he (by omega)), ?_⟩
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h₀)]
  exact Nat.find_spec he

/-- B10 multiplication table and all prefixes, using the two classical inputs. -/
theorem tables (mt : Mertens) (ballot : ∃ A, Ballot A) : Tables := by
  obtain ⟨A,b⟩ := ballot
  obtain ⟨T,hT⟩ := exists_wide
  obtain ⟨C,hC,h⟩ := excursions b
  have ht : 0 < T := by linarith [hT.large]
  have hc : 1 ≤ heightConstant C := by unfold heightConstant; linarith
  refine ⟨T,heightConstant C,by linarith [hT.large],hc,fun ε hε => ?_⟩
  let ξ := min ε (1 / (12 * heightConstant C))
  have hξ : 0 < ξ := lt_min hε (div_pos zero_lt_one (by linarith))
  obtain ⟨K,hK,hcmp⟩ := density_comparison T ξ ht hξ
  have hr : 0 < prefixConstant T C A := by
    have hA := zero_lt_one.trans_le b.large
    have hp : 0 < C := by linarith
    have h₂ : 0 < log 2 := by positivity
    unfold prefixConstant
    positivity
  refine ⟨ξ,prefixConstant T C A,constant C A T ξ K ^ 2,hξ,min_le_left _ _,hr,
    pow_pos (constant_pos hC b.large ht hξ hK) _,?_⟩
  have hl := tendsto_log_atTop.comp X_tendsto
  filter_upwards [hl.eventually (eventually_ge_atTop 3000), hl.eventually
    (eventually_ge_atTop (T/ξ)), hcmp, eventually_ge_atTop 2] with i hi hx hd hip
  have hx' : T ≤ ξ * log (X i) := by rw [mul_comm]; exact (div_le_iff₀ hξ).mp hx
  obtain ⟨m,hm,hm'⟩ := last_bin ht hx'
  obtain ⟨s,hs,hwt⟩ := h m
  have hden : density i ≤ K * (2 ^ (-c*m : ℝ) * decay m) := by
    simpa [decay, div_eq_mul_inv] using (hd m hm hm').1
  exact construct mt hT hC b hξ (min_le_right _ _) hK hi hip hm hm' hden hs hwt

end BeyondBox.BilliardTable
