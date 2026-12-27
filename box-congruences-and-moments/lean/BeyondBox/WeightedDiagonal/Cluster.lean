module

public import BeyondBox.WeightedDiagonal.Grid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Clustering a positive-density subset of an unequal box
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

variable {n d p L K : ℕ} {H : ℝ}

/-- A weighted box centered at the origin, allowing a constant dilation. -/
def InBox (w : Fin n → ℕ) (K : ℕ) (H : ℝ) (x : Fin n → ℤ) : Prop :=
  ∀ i, |(x i : ℝ)| ≤ K * H ^ w i

theorem progression_grid {w : Fin n → ℕ} (hw : ∑ i, w i = d) (hw₁ : ∀ i, 1 ≤ w i)
    {E : Finset (Fin n → ℤ)} (he : E.Nonempty) (hp : 0 < p) (hL : 0 < L)
    (hH : 0 ≤ H) (hb : H ≤ p * (L : ℝ)) (hx : ∀ x ∈ E, InBox w K H x)
    (hm : ∀ x ∈ E, ∀ y ∈ E, Matches w p x y) :
    ∃ D : Fin n → Finset ℤ, (∀ x ∈ E, ∀ i, x i ∈ D i) ∧ (∀ i, L ≤ (D i).card) ∧
      (∏ i, (D i).card) ≤ (4*K+3)^n * L^d := by
  obtain ⟨a,ha⟩ := he
  let J (i : Fin n) := (2*K+1) * L^w i
  let D (i : Fin n) := (Icc (-(J i : ℤ)) (J i : ℤ)).image
    fun z => a i + (p : ℤ)^w i * z
  have hc (i : Fin n) : (D i).card = 2 * J i + 1 := by
    have hi : Function.Injective (fun z : ℤ => a i + (p : ℤ)^w i * z) :=
      fun _ _ h => mul_left_cancel₀ (by positivity) (add_left_cancel h)
    unfold D
    rw [card_image_of_injective _ hi, Int.card_Icc]
    omega
  refine ⟨D,?_,?_,?_⟩
  · intro x h i
    obtain ⟨z,hz⟩ := hm a ha x h i
    have hz' : |(z : ℝ)| ≤ J i := by
      apply le_of_mul_le_mul_left _ (show 0 < (p : ℝ)^w i by positivity)
      have hza : (x i : ℝ) - a i = (p : ℝ)^w i * z := by exact_mod_cast hz
      rw [← abs_of_pos (show 0 < (p : ℝ)^w i by positivity), ← abs_mul, ← hza,
        abs_of_pos (show 0 < (p : ℝ)^w i by positivity)]
      calc
        _ ≤ |(x i : ℝ)| + |(a i : ℝ)| := abs_sub _ _
        _ ≤ K * H^w i + K * H^w i := add_le_add (hx _ h i) (hx _ ha i)
        _ ≤ K * ((p : ℝ) * L)^w i + K * ((p : ℝ) * L)^w i := by gcongr
        _ ≤ _ := by
          unfold J
          push_cast
          rw [mul_pow]
          nlinarith only [show 0 ≤ (p : ℝ)^w i * (L : ℝ)^w i by positivity]
    have hi : |z| ≤ (J i : ℤ) := by exact_mod_cast hz'
    exact mem_image.mpr ⟨z, mem_Icc.mpr (abs_le.mp hi), by omega⟩
  · intro i
    have hj : L ≤ J i :=
      (Nat.le_self_pow (Nat.ne_of_gt (hw₁ i)) L).trans (Nat.le_mul_of_pos_left _ (by omega))
    rw [hc]
    omega
  · calc
      _ ≤ ∏ i, ((4*K+3) * L^w i) := prod_le_prod fun i _ => by
        rw [hc]
        have ht := show 0 < L ^ w i by positivity
        unfold J
        nlinarith
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        prod_pow_eq_pow_sum, hw]

end BeyondBox.WeightedDiagonal

namespace BeyondBox.WeightedDiagonal

open Filter MvPolynomial
variable {n d s D K : ℕ} {c H : ℝ}

/-- Choose the clustering scale after the Zariski exceptional polynomial is fixed.
The constant scale loss absorbs the degree for every large height. -/
theorem degree_scale (A Q C s : ℕ) (hc : 0 < c) :
    ∃ L : ℕ, 0 < L ∧ ∀ V W : ℕ, 0 < V → c * (V : ℝ) ≤ Q * (W : ℝ) →
      A * (C * V)^s < L * W^s := by
  obtain ⟨L,hL⟩ := exists_nat_gt (((A : ℝ) * (C * (Q : ℝ))^s) / c^s)
  have hL' : 0 < L := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hL)
  refine ⟨L,hL',fun V W hv h => ?_⟩
  have hp : 0 < c * (V : ℝ) := mul_pos hc (Nat.cast_pos.mpr hv)
  have hw : 0 < (W : ℝ) := pos_of_mul_pos_right (hp.trans_le h) (Nat.cast_nonneg _)
  have hr : (A : ℝ) * ((C : ℝ) * V)^s < L * (W : ℝ)^s := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ c^s by positivity)
    calc
      _ = A * ((C : ℝ) * (c * V))^s := by simp only [mul_pow]; ring
      _ ≤ A * ((C : ℝ) * (Q * (W : ℝ)))^s := by gcongr
      _ = A * ((C : ℝ) * Q)^s * W^s := by simp only [mul_pow]; ring
      _ < L * c^s * W^s := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mp hL)
        (by positivity)
      _ = _ := by ring
  exact_mod_cast hr

theorem rescaled_volume {Q L p W E : ℕ} (hH : 0 < H)
    (he : c * H^d ≤ E) (hm : E ≤ 2 * p^d * W)
    (hp : (p : ℝ) * L ≤ Q * H) :
    c * ((L^d : ℕ) : ℝ) ≤ (↑(2 * Q^d : ℕ) : ℝ) * W := by
  push_cast
  apply le_of_mul_le_mul_left _ (show 0 < H^d by positivity)
  have hm' : (E : ℝ) ≤ 2 * (p : ℝ)^d * W := by exact_mod_cast hm
  calc
    _ = c * H^d * L^d := by ring
    _ ≤ (2 * (p : ℝ)^d * W) * L^d := mul_le_mul_of_nonneg_right (he.trans hm') (by positivity)
    _ = 2 * ((p : ℝ) * L)^d * W := by rw [mul_pow]; ring
    _ ≤ 2 * ((Q : ℝ) * H)^d * W := by gcongr
    _ = _ := by rw [mul_pow]; ring

theorem scaling_floor (D L N : ℕ) (hL : 0 < L) :
    ∀ᶠ H : ℝ in atTop, 0 < H ∧ ∃ T : ℕ, 1 < T ∧ N ≤ T ∧
      T * (L : ℝ) ≤ H ∧ H < (T + 1 : ℝ) * L ∧ H^D ≤ (T : ℝ)^(D+1) := by
  let B := (2*L)^D + N + 2
  filter_upwards [eventually_ge_atTop ((B : ℝ) * L)] with H hH
  have hl : 0 < (L : ℝ) := by positivity
  have hb : 2 ≤ B := by unfold B; omega
  have hp : 0 < H := lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (show 0 < B by omega)) hl) hH
  let T := ⌊H / L⌋₊
  have ht : B ≤ T := Nat.le_floor ((le_div_iff₀ hl).mpr hH)
  have hT : 1 < T := by omega
  have hu : H < (T + 1 : ℝ) * L :=
    (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)
  refine ⟨hp,T,hT,by unfold B at ht; omega,
    (le_div_iff₀ hl).mp (Nat.floor_le (by positivity)),hu,?_⟩
  have hn : (2 * (L : ℝ))^D ≤ T := by
    exact_mod_cast (show (2*L)^D ≤ T by unfold B at ht; omega)
  have htt : 1 ≤ (T : ℝ) := by exact_mod_cast hT.le
  have h' : H ≤ T * (2 * (L : ℝ)) := by nlinarith
  calc
    _ ≤ ((T : ℝ) * (2 * L))^D := by gcongr
    _ ≤ (T : ℝ)^(D+1) := by rw [mul_pow, pow_succ]; gcongr

/-- A positive-density set supplies a tuple outside the exceptional hypersurface
on one common residue progression avoiding the chart boundary. -/
theorem cluster {w : Fin n → ℕ} (hw : ∑ i, w i = d) (hw₁ : ∀ i, 1 ≤ w i)
    (K D N : ℕ) (hc : 0 < c) {P : MvPolynomial (Fin (s*n)) ℤ} (hP : P ≠ 0)
    (a : (Fin n → ℤ) → ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ H : ℝ in atTop, ∀ E : Finset (Fin n → ℤ),
      c * H^d ≤ E.card → (∀ x ∈ E, InBox w K H x ∧ 0 < a x ∧ (a x : ℝ) ≤ H^D) →
      ∃ p : ℕ, p.Prime ∧ N < p ∧ H ≤ (p : ℝ) * L ∧
        ∃ x : Fin s → Fin n → ℤ, (∀ j, x j ∈ E ∧ ¬ p ∣ a (x j)) ∧
          (∀ j j', Matches w p (x j) (x j')) ∧ eval (flatten x) P ≠ 0 := by
  let Q := 2 ^ (2 * (D+1) + 1)
  obtain ⟨L,hL,hl⟩ := degree_scale (∑ i, P.degreeOf i) (2*Q^d) ((4*K+3)^n) s hc
  refine ⟨L,hL,?_⟩
  filter_upwards [scaling_floor D L N hL] with H hH
  obtain ⟨hH,T,ht,hn,htl,htu,htd⟩ := hH
  intro E he hx
  obtain ⟨p,hp,htp,hpu,W,hW,hm,ha,hmatch⟩ := weighted_class (D := D+1) w hw E a ht
    (fun x h => ⟨(hx x h).2.1, by exact_mod_cast (hx x h).2.2.trans htd⟩)
  have hQ : (p : ℝ) * L ≤ Q * H := by
    have hq : (p : ℝ) ≤ Q * (T : ℝ) := by exact_mod_cast hpu
    calc
      _ ≤ Q * (T : ℝ) * L := by gcongr
      _ ≤ Q * H := by rw [mul_assoc]; gcongr
  have hr : H ≤ (p : ℝ) * L := htu.le.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show T+1 ≤ p from htp)) (by positivity))
  have hwe : W.Nonempty := by
    have he' : 0 < E.card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) he)
    by_contra hw'
    rw [not_nonempty_iff_eq_empty.mp hw', card_empty, mul_zero] at hm
    omega
  obtain ⟨A,hi,hc',hu⟩ := progression_grid hw hw₁ hwe hp.pos hL hH.le hr
    (fun x h => (hx x (hW h)).1) hmatch
  have hs := hl (L^d) W.card (by positivity) (rescaled_volume hH he hm hQ)
  obtain ⟨x,hx',hne⟩ := tuple_escape hP A W hi hL hc'
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu s)).trans_lt hs)
  exact ⟨p,hp,hn.trans_lt htp,hr,x,fun j => ⟨hW (hx' j),ha _ (hx' j)⟩,
    fun i j => hmatch _ (hx' i) _ (hx' j),hne⟩

end BeyondBox.WeightedDiagonal
