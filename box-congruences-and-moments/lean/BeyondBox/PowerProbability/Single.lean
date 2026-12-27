module

public import BeyondBox.PowerProbability.Activation
public import BeyondBox.PowerProbability.Interleaving
public import BeyondBox.UniformLittlewood.Factor

/-!
# Winning on sequences with disjoint stages
-/

@[expose] public section

noncomputable section

open Filter BeyondBox.UniformLittlewood
open scoped Classical

namespace BeyondBox.PowerProbability

def deletionStrategy (Y : Set ℝ) (R β a : ℝ) (p : ℕ) : Strategy :=
  rule (chooseDeletion Y R β a p)

variable {Y : Set ℝ} {p : ℕ} {R β a : ℝ}
    (hp : 0 < p) (hY : sparse Y R) (hR : 1 < R)
    (hβ : 0 < β) (hβ' : β < 1/3) (hRβ : R * β = 2)
    (ha : 0 < a) (ha' : a * R = 1/10)

include hp hY hR hβ hβ' hRβ ha ha' in
theorem protected_height {b : ℕ → Turn} (hb : Legal β (deletionStrategy Y R β a p) b)
    {x : ℝ} (hx : ∀ n, |x - (b n).center| ≤ (b n).radius)
    {Q : ℝ} (hQ : Q ∈ Y) (h₀ : a < (b 0).radius * Q) :
    β ^ 2 * a / 2 ≤ U {p} Q x 0 := by
  have hQ' := (hY _ hQ).1
  have hq := zero_lt_one.trans_le hQ'
  have hr := zero_lt_one.trans hR
  refine U_lower hQ' fun n hn hnQ => le_of_not_gt fun hbad => ?_
  obtain ⟨m, e, v, hm, he, hv⟩ := center_of_bad (show p ∈ ({p} : Set ℕ) by simp)
    hn hq hbad
  rw [Set.sdiff_self, smoothPart_empty] at he
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near hm' hR
  rw [pow_succ'] at hi'
  have hmQ : (m : ℝ) ≤ Q := by
    refine le_trans ?_ hnQ
    exact_mod_cast Nat.le_of_dvd hn ⟨1 * p^e, by rw [he, mul_comm]⟩
  have hd : 0 < Q * R^i := by positivity
  have ht : a / (Q * R^i) < (b 0).radius := by
    rw [div_lt_iff₀ hd, ← mul_assoc]
    exact h₀.trans_le (le_mul_of_one_le_right (by have := hb.positive 0; positivity)
      (one_le_pow₀ hR.le))
  obtain ⟨k, hlo, hhi⟩ := hb.crosses hβ hβ' (fun j => deletion_close hβ (hb.positive j))
    (div_pos ha hd) ht
  rw [← mul_div_assoc, div_lt_iff₀ hd] at hlo
  have hact : Active Y R β a (b k) Q i :=
    ⟨hQ, hi.trans hmQ, hlo, (le_div_iff₀ hd).mp hhi⟩
  let z := (v : ℝ) / n
  have hz : |x - z| < β / 2 * (b k).radius := by
    refine hv.trans_le ?_
    refine (div_le_div_of_nonneg_left (by positivity) hd
      (mul_le_mul_of_nonneg_left hi hq.le)).trans ?_
    rw [div_le_iff₀ hd]
    linarith [mul_lt_mul_of_pos_left hlo (half_pos hβ)]
  have hz' : atRisk Y R β a p (b k) z := by
    refine ⟨Q, i, e, m, v, hact, hm, by rw [← he]; exact hnQ, hi', ?_, ?_⟩
    · unfold z
      rw [he]
    · have h := abs_sub_le (b k).center x z
      rw [abs_sub_comm (b k).center x] at h
      linarith [hx k]
  have havoids := hb.avoids hx k
  change β * (b k).radius < |x - chooseDeletion Y R β a p (b k)| at havoids
  rw [deletion_eq hp hY hR hRβ hβ' ha ha' (hb.positive k) hz'] at havoids
  nlinarith [hb.positive k]

def eventuallyPositive (p : ℕ) (Q : ℕ → ℝ) : Set ℝ :=
  {x | ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, δ ≤ U {p} (Q j) x 0}

/-- For every fixed game parameter it is enough that a tail of the
height sequence has pairwise separated stages. -/
theorem guard_sparse (hp : 0 < p) {Q : ℕ → ℝ} (ht : Tendsto Q atTop atTop)
    (hs : ∀ R : ℝ, 1 < R → ∃ Y : Set ℝ, sparse Y R ∧ ∀ᶠ j in atTop, Q j ∈ Y) :
    Guards (eventuallyPositive p Q) := by
  intro β hβ hβ'
  let R := 2 / β
  have hR : 1 < R := (lt_div_iff₀ hβ).mpr (by linarith)
  have hRβ : R * β = 2 := div_mul_cancel₀ _ hβ.ne'
  let a := (1/10) / R
  have hr := zero_lt_one.trans hR
  have ha : 0 < a := by unfold a; positivity
  have ha' : a * R = 1/10 := div_mul_cancel₀ _ hr.ne'
  obtain ⟨Y, hY, he⟩ := hs R hR
  refine ⟨chooseDeletion Y R β a p, fun b hb x hx => ?_⟩
  refine ⟨β^2 * a / 2, by positivity, ?_⟩
  filter_upwards [he, (ht.const_mul_atTop (hb.positive 0)).eventually
    (eventually_gt_atTop a)] with j hj hj'
  exact protected_height hp hY hR hβ hβ' hRβ ha ha' hb hx hj hj'

end BeyondBox.PowerProbability
