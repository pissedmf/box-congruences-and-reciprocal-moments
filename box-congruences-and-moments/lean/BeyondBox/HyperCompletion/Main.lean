module

public import BeyondBox.HyperCompletion.Mean
public import BeyondBox.HyperCompletion.Expansion
public import BeyondBox.HyperCompletion.Loss
public import BeyondBox.HyperCompletion.Complete
public import BeyondBox.HyperCompletion.Restricted
public import BeyondBox.HyperCompletion.Signed
public import BeyondBox.HyperCompletion.Bridge

/-!
# Uniform short-interval bounds for the averaged hyperbola kernel
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Pairs.Size BeyondBox.Pairs.Targets
open scoped Classical

namespace BeyondBox.HyperCompletion

/-- A subpower bound for the harmonic losses, increasing with the ambient modulus. -/
def logCap (q : ℕ) : ℝ := 4 * (1 + Real.log q)

theorem logCap_subpower : Subpower logCap :=
  (Subpower.const (c := 4) (by norm_num)).mul subpower_log

theorem height_le_logCap {q Q : ℕ} (hQ : 1 ≤ Q) (hq : Q ≤ q) : height Q ≤ logCap q := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast hQ.trans hq
  have h : (1 : ℝ) + Q ≤ 2*q := by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    have : (Q : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by norm_num) hp.ne'] at hl
  unfold height logCap
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

def tauCap : ℕ → ℝ := envelope (fun q => (q.divisors.card : ℝ))

theorem tauCap_subpower : Subpower tauCap := subpower_tau.envelope

theorem tau_le {q Q : ℕ} (hQ : 1 ≤ Q) (hq : Q ≤ q) : (Q.divisors.card : ℝ) ≤ tauCap q :=
  le_envelope (fun n => (n.divisors.card : ℝ)) hQ (hq.trans (Nat.le_self_pow (by decide) q))

/-- Uniform estimate for the Fourier coefficients away from zero. -/
def OffDiagonal (M : ℕ → ℝ) (E : ℕ → ℕ → ℝ) : Prop :=
  ∀ (q Q : ℕ) [NeZero Q], 1 < Q → Q ≤ q → ∀ (a : ℤ), IsCoprime a (Q : ℤ) →
    ∀ K : ℕ, 0 < K → ∀ t : ZMod Q, t ≠ 0 →
      ‖R a K t‖ ≤ M q * E Q K * (Q.gcd t.val : ℝ)

theorem short_with_loss {M : ℕ → ℝ} {E : ℕ → ℕ → ℝ} (hM : Subpower M)
    (hE : ∀ Q K, 0 ≤ E Q K) (h : OffDiagonal M E) :
    ShortBound (fun q => M q * tauCap q * logCap q) E := by
  have hs := (hM.mul tauCap_subpower).mul logCap_subpower
  intro q Q _ hQ hq a ha K hK l T
  have hq' := (zero_lt_one.trans hQ).trans_le hq
  have hm := (hM.pos hq').le
  have he := hE Q K
  refine (complete_bound hQ ha hK (mul_nonneg hm he) (h q Q hQ hq a ha K hK) l T).trans ?_
  rw [mul_add]
  refine add_le_add (le_mul_of_one_le_left (by positivity) (hs.1 q hq')) ?_
  calc
    _ ≤ M q * E Q K * tauCap q * logCap q := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (tau_le hQ.le hq) (mul_nonneg hm he))
        (height_le_logCap hQ.le hq) (hp Q)
        (mul_nonneg (mul_nonneg hm he) (tauCap_subpower.pos hq').le)
    _ = _ := by ring

theorem gcd_product_le {q Q n : ℕ} [NeZero Q] (h : Q ≤ q) :
    Q * Nat.gcd n Q ≤ q^2 := by
  rw [sq]
  exact Nat.mul_le_mul h ((Nat.gcd_le_right n (NeZero.pos Q)).trans h)

theorem offDiagonal_weil (hw : WeilEstermann) : OffDiagonal (fun q => tauCap q ^ 3) errorWeil := by
  intro q Q _ hQ hq a ha K hK t _
  have hr : 1 ≤ t.val.gcd Q := Nat.gcd_pos_of_pos_right _ (NeZero.pos Q)
  have hm : 1 ≤ Q * t.val.gcd Q := Nat.mul_pos (NeZero.pos _) hr
  have hτ := tau_le hQ.le hq
  have hτ' : ((Q * t.val.gcd Q).divisors.card : ℝ) ≤ tauCap q :=
    le_envelope (fun n => (n.divisors.card : ℝ)) hm (gcd_product_le hq)
  have hs : Real.sqrt (Nat.gcd t.val Q) ≤ (Nat.gcd t.val Q : ℝ) := by
    have ho : (1 : ℝ) ≤ t.val.gcd Q := by exact_mod_cast hr
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans ho, le_self_pow₀ ho (by decide)⟩
  have htp := tauCap_subpower.pos (hQ.le.trans hq)
  refine (R_weil hw hQ ha hK t).trans ?_
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  calc
    _ ≤ (Q : ℝ) * (tauCap q * tauCap q ^ 2 *
          (Real.sqrt Q * (t.val.gcd Q : ℝ))) := by gcongr
    _ = _ := by rw [Nat.gcd_comm Q, errorWeil]; ring

/-- Explicit finite-modulus estimate from the complete Kloosterman bound. -/
theorem short_weil_explicit (hw : WeilEstermann) :
    ShortBound (fun q => tauCap q ^ 3 * tauCap q * logCap q) errorWeil :=
  short_with_loss (tauCap_subpower.pow 3) (fun Q K => by unfold errorWeil; positivity)
    (offDiagonal_weil hw)

/-- C02 completion lemma from classical complete sums. -/
theorem short_weil (hw : WeilEstermann) : ∃ L, Subpower L ∧ ShortBound L errorWeil :=
  ⟨_, ((tauCap_subpower.pow 3).mul tauCap_subpower).mul logCap_subpower,
    short_weil_explicit hw⟩

private theorem bh_algebra {Q K b B x y r : ℝ} (hQ : 0 ≤ Q) (hb : 0 ≤ b) (hbB : b ≤ B)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 1 ≤ y) (hr : 1 ≤ r) :
    Q * (4 * (b * (1 + r*Q/K^2*x^2))) ≤ 4 * B * y^2 * (Q + Q^2/K^2) * r := by
  have hB := hb.trans hbB
  have hr' := zero_le_one.trans hr
  have hy' := hx.trans hxy
  have h1 : 1 ≤ r * y^2 := one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hy)
  calc
    _ ≤ Q * (4 * (B * (r*y^2 + r*Q/K^2*y^2))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul hbB (add_le_add h1 ?_) (by positivity) hB) (by norm_num)) hQ
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) (by positivity)
    _ = _ := by ring

theorem offDiagonal_BH {B : ℕ → ℝ} (hL : Subpower B) (hB : BoxBound B) :
    OffDiagonal (fun q => 4 * envelope B q * logCap q ^ 2) errorBH := by
  intro q Q _ hQ hq a ha K hK t _
  have hr : 1 ≤ t.val.gcd Q := Nat.gcd_pos_of_pos_right _ (NeZero.pos Q)
  have hm : 1 ≤ Q * t.val.gcd Q := Nat.mul_pos (NeZero.pos _) hr
  refine (R_BH hB hL hQ ha hK t).trans ?_
  rw [errorBH, Nat.gcd_comm Q]
  have hx : 0 ≤ Real.log (1 + (Q : ℝ)) := Real.log_nonneg (by simp)
  refine bh_algebra (Nat.cast_nonneg Q) (hL.pos hm).le
    (le_envelope B hm (gcd_product_le hq)) (by positivity) ?_
    (logCap_subpower.1 q (hQ.le.trans hq)) (by exact_mod_cast hr)
  exact le_trans (by unfold height; linarith) (height_le_logCap hQ.le hq)

/-- Explicit finite-modulus estimate in terms of the loss of the box hypothesis. -/
theorem short_BH_explicit {B : ℕ → ℝ} (hL : Subpower B) (hB : BoxBound B) :
    ShortBound (fun q => 4 * envelope B q * logCap q ^ 2 * tauCap q * logCap q) errorBH := by
  have hs := ((Subpower.const (c := 4) (by norm_num)).mul hL.envelope).mul
    (logCap_subpower.pow 2)
  exact short_with_loss hs (fun Q K => by unfold errorBH; positivity) (offDiagonal_BH hL hB)

/-- C02 completion estimate under the translated box hypothesis. -/
theorem short_BH (hb : BH) : ∃ L, Subpower L ∧ ShortBound L errorBH := by
  obtain ⟨B, hL, hB⟩ := hb
  have hs := ((Subpower.const (c := 4) (by norm_num)).mul hL.envelope).mul
    (logCap_subpower.pow 2)
  exact ⟨_, (hs.mul tauCap_subpower).mul logCap_subpower, short_BH_explicit hL hB⟩

/-- The formulation with at most T consecutive integers, allowing a real upper bound. -/
theorem ShortBound.subset {L : ℕ → ℝ} {E : ℕ → ℕ → ℝ}
    (h : ShortBound L E) (hs : Subpower L)
    {q Q : ℕ} [NeZero Q] (hQ : 1 < Q) (hq : Q ≤ q) {a : ℤ} (ha : IsCoprime a (Q : ℤ))
    {K : ℕ} (hK : 0 < K) {l : ℤ} {n : ℕ} {T : ℝ} (hn : (n : ℝ) ≤ T)
    {S : Finset ℤ} (hS : S ⊆ Ico l (l + n)) :
    (∑ z ∈ S, ‖C a K (z : ZMod Q)‖^2) ≤ L q * (T * Q / K + E Q K) := by
  refine (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)).trans
    ((h q Q hQ hq a ha K hK l n).trans ?_)
  have hL := hs.pos (hQ.le.trans hq)
  gcongr

theorem short_of_strict (h : BoxMoments.Leading.StrictRanges (fun _ : Fin 2 => 1)) :
    ∃ L, Subpower L ∧ ShortBound L errorBH := short_BH (BH_of_strict h)

end BeyondBox.HyperCompletion
