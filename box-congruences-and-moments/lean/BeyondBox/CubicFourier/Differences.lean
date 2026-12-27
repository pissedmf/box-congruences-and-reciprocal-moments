module

public import BeyondBox.CubicFourier.Profile
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import BeyondBox.CubicFourier.Centered
public import Mathlib.Data.ZMod.Basic

/-!
# Order-two Fourier decay from variation on a cyclic group
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open scoped Real ComplexConjugate

variable {N : ℕ} [NeZero N]

def transform (w : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  ∑ z, w z * ZMod.stdAddChar (z * k)

def difference (w : ZMod N → ℂ) (z : ZMod N) := w (z - 1) - w z

theorem transform_bound (w : ZMod N → ℂ) (k : ZMod N) :
    ‖transform w k‖ ≤ ∑ z, ‖w z‖ := by
  apply norm_sum_le_of_le
  intro z _
  simp [ZMod.stdAddChar_apply]

theorem transform_difference (w : ZMod N → ℂ) (k : ZMod N) :
    transform (difference w) k = transform w k * (ZMod.stdAddChar k - 1) := by
  unfold transform difference
  simp only [sub_mul, sum_sub_distrib]
  rw [mul_sub, mul_one, sum_mul]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun z => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, add_mul, one_mul,
    AddChar.map_add_eq_mul, mul_assoc]

theorem small_chord {n : ℕ} (hn : 2 * n ≤ N) :
    (n : ℝ) / N ≤ ‖ZMod.stdAddChar (n : ZMod N) - 1‖ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h₁ : 2 * (n : ℝ) ≤ N := by exact_mod_cast hn
  let x := π * n / N
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ π / 2 := by
    unfold x
    rw [div_le_div_iff₀ hN (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le]
  have he : ZMod.stdAddChar (n : ZMod N) = Complex.exp (Complex.I * ((2 * x : ℝ) : ℂ)) := by
    rw [← Int.cast_natCast, ZMod.stdAddChar_coe]
    unfold x
    push_cast
    congr 1
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * x / 2 = x by ring,
    Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  have h := Real.mul_le_sin hx hx'
  rw [show 2 / π * x = 2 * ((n : ℝ) / N) by unfold x; field_simp] at h
  linarith [show 0 ≤ (n : ℝ) / N by positivity]

theorem oriented_chord {n : ℕ} {s : Bool} {k : ZMod N} (hn : 2 * n ≤ N)
    (h : k = if s then (n : ZMod N) else -(n : ZMod N)) :
    (n : ℝ) / N ≤ ‖ZMod.stdAddChar k - 1‖ := by
  cases s
  · change k = -(n : ZMod N) at h
    have hh : 0 < ringChar (ZMod N) := by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos N
    have hc : conj (ZMod.stdAddChar (n : ZMod N)) = ZMod.stdAddChar k := by
      rw [h, AddChar.starComp_apply hh, AddChar.inv_apply]
    rw [← hc, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj]
    exact small_chord hn
  · change k = (n : ZMod N) at h
    rw [h]
    exact small_chord hn

theorem signed_index (z : ZMod N) :
    ∃ s : Bool, ∃ n : ℕ, 2 * n ≤ N ∧ z = if s then (n : ZMod N) else -(n : ZMod N) := by
  have hz := z.val_lt
  by_cases h : 2 * z.val ≤ N
  · exact ⟨true,z.val,h,(ZMod.natCast_zmod_val z).symm⟩
  · refine ⟨false,N - z.val,by omega,?_⟩
    change z = -((N - z.val : ℕ) : ZMod N)
    rw [Nat.cast_sub hz.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_neg]

variable {M L : ℝ}

theorem transform_decay (w : ZMod N → ℂ) (hl : 0 < L)
    (hw : ∑ z, ‖w z‖ ≤ M * L)
    (hd : (∑ z, ‖difference (difference w) z‖) * L ≤ M)
    (k : ZMod N) (n : ℕ) (h : (n : ℝ) / N ≤ ‖ZMod.stdAddChar k - 1‖) :
    ‖transform w k‖ * (1 + n * L / N) ^ 2 ≤ 4 * M * L := by
  have h0 := (transform_bound w k).trans hw
  have h1 := (mul_le_mul_of_nonneg_right (transform_bound (difference (difference w)) k) hl.le).trans hd
  rw [transform_difference, transform_difference, norm_mul, norm_mul] at h1
  have h2 : (n : ℝ) * L / N ≤ ‖ZMod.stdAddChar k - 1‖ * L := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right h hl.le
  have h3 : ‖transform w k‖ * (n * L / N) ^ 2 ≤ M * L := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 2) (norm_nonneg _)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h1 hl.le)
  have h4 := mul_nonneg (norm_nonneg (transform w k)) (sq_nonneg (1 - n * L / N))
  linarith

/-- No Poisson formula is required for the terminal two-dimensional completion.
Discrete smoothness on the cyclic group supplies the profile. -/
def profile_of_differences {p : ℕ} [Fact p.Prime]
    (w : ZMod (p ^ 2) → ℂ) (m : ZMod (p ^ 2)) (hu : IsUnit m) (hl : 0 < L)
    (hw : ∑ z, ‖w z‖ ≤ M * L)
    (hd : (∑ z, ‖difference (difference w) z‖) * L ≤ M) :
    Profile p L (4 * M) (fun x => ‖transform w (m * x)‖) := by
  choose s n h using fun x : ZMod (p ^ 2) => signed_index (m * x)
  refine ⟨m,hu,s,n,fun x => (h x).2,fun _ => norm_nonneg _,fun x => ?_⟩
  have h' := transform_decay w hl hw hd (m * x) (n x) (oriented_chord (h x).1 (h x).2)
  rwa [Nat.cast_pow] at h'

end BeyondBox.CubicFourier

namespace BeyondBox.CubicFourier

variable {p : ℕ} [NeZero p]

def jump (a : ZMod p → ℂ) (x : ZMod p) := ‖a (x + 1) - a x‖

omit [NeZero p] in
theorem walk (a : ZMod p → ℂ) (x : ZMod p) (n : ℕ) :
    ‖a (x + n) - a x‖ ≤ ∑ i ∈ range n, jump a (x + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ, ← add_assoc]
    have ht := dist_triangle (a (x + n + 1)) (a (x + n)) (a x)
    simp only [dist_eq_norm] at ht
    exact ht.trans (by rw [add_comm]; exact add_le_add ih le_rfl)

theorem variation (a : ZMod p → ℂ) (x y : ZMod p) :
    ‖a y - a x‖ ≤ ∑ z, jump a z := by
  let n := (y - x).val
  have hn : n < p := (y - x).val_lt
  have hi : Set.InjOn (fun i : ℕ => x + (i : ZMod p)) ↑(range n) := by
    intro i hi j hj e
    have h := congrArg ZMod.val (add_left_cancel e)
    rwa [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans hn),
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans hn)] at h
  have he : x + (n : ZMod p) = y := by
    unfold n
    rw [ZMod.natCast_zmod_val, add_comm, sub_add_cancel]
  have hw := walk a x n
  rw [he, ← sum_image hi] at hw
  exact hw.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => norm_nonneg _)

variable {M L : ℝ}

theorem residue_weight (a : ZMod p → ℂ) (hM : 0 ≤ M) (hp : (p : ℝ) ≤ L)
    (ha : ∑ x, ‖a x‖ ≤ M * L) (hj : ∑ x, jump a x ≤ M) (x) :
    ‖a x‖ * Fintype.card (ZMod p) ≤ 2 * M * L := by
  have h (y) : ‖a x‖ ≤ ‖a y‖ + M := by
    have hxy := (variation a y x).trans hj
    linarith [norm_sub_norm_le (a x) (a y)]
  calc
    _ = ∑ _y : ZMod p, ‖a x‖ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ y, (‖a y‖ + M) := sum_le_sum fun y _ => h y
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_right hp hM]

theorem balanced (a b : ZMod p → ℂ) (hM : 0 ≤ M) (hp : (p : ℝ) ≤ L)
    (ha : ∑ x, ‖a x‖ ≤ M * L) (ha' : ∑ x, jump a x ≤ M)
    (hb : ∑ y, ‖b y‖ ≤ M * L) (hb' : ∑ y, jump b y ≤ M) :
    PeriodMass a b (b 0) L (2 * M) := by
  have hl := (Nat.cast_nonneg p).trans hp
  refine ⟨ha.trans (by nlinarith), residue_weight a hM hp ha ha',
    residue_weight b hM hp hb hb' 0, fun y => ?_⟩
  exact (variation b 0 y).trans (hb'.trans (by linarith))

end BeyondBox.CubicFourier
