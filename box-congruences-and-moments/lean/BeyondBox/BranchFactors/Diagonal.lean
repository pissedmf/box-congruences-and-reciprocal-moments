module

public import BeyondBox.BranchFactors.Model
public import BeyondBox.BranchFactors.Scale

/-!
# The radical distribution by comparison at an auxiliary prime
-/

@[expose] public section

noncomputable section

open Finset Real BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.BranchFactors

variable {τ : Type*} {pairs : Datum → Prop} {A : Reduced τ} {s : ℕ}

/-- A finite-subset formulation also bounds sets given by predicates. -/
def Dyadic (h W : τ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (H Y : ℝ), 2 ≤ H → 1 ≤ Y →
  ∀ S : Finset τ, (∀ t ∈ S, H ≤ h t ∧ h t < 2 * H ∧ Y ≤ W t) →
  (S.card : ℝ) ≤ C * H ^ ε * (1 + H ^ 2 / Y)

def Pointwise (h W : τ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ t, W t ≤ C * h t ^ (2+ε)

theorem Blowups.dyadic_at (D : Blowups pairs A s) (hv : Truncated pairs)
    (hs : 3 ≤ s) (ε : ℝ) (he : 0 < ε) (hex : 4 + s * (ε/8) ≤ (s - 2 : ℝ) * (ε/2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H Y : ℝ), 2 ≤ H → 1 ≤ Y →
    ∀ S : Finset τ, (∀ t ∈ S, H ≤ A.h t ∧ A.h t < 2 * H ∧ Y ≤ A.W t) →
    (S.card : ℝ) ≤ C * H ^ ε * (1 + H ^ 2 / Y) := by
  obtain ⟨P,B,hP,hcomp⟩ := D.comparison hs hv (ε/8) (by positivity)
  obtain ⟨d,hd⟩ := exists_nat_gt ((A.r : ℝ) / (ε/2))
  have hd' : (A.r : ℝ) < ε / 2 * d := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hd
  let E := ((s : ℝ) * ((2 + ε/8) * log 2) + B) / ((s : ℝ) - 2)
  let c := max (max 1 (D.N:ℝ)) (max (A.C * 2 ^ A.r + 1) (exp (E+1)))
  have hc : 1 ≤ c := le_max_of_le_left (le_max_left _ _)
  have hn : (D.N : ℝ) ≤ c := le_max_of_le_left (le_max_right _ _)
  have hcg : A.C * 2 ^ A.r < c :=
    lt_of_lt_of_le (by linarith : A.C * 2 ^ A.r < A.C * 2 ^ A.r + 1)
      (le_max_of_le_right (le_max_left _ _))
  have hg : (s : ℝ) * ((2 + ε/8) * log 2) + B < (s - 2 : ℝ) * log c := by
    have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
    rw [mul_comm ((s:ℝ)-2),← div_lt_iff₀ (by linarith : 0 < (s:ℝ)-2)]
    exact lt_of_lt_of_le (by linarith : E < E+1)
      ((le_log_iff_exp_le (by linarith : 0 < c)).mpr (le_max_of_le_right (le_max_right _ _)))
  let w : ℕ := D.chart.mult * width P
  refine ⟨(d:ℝ) * ((2:ℝ)^d+1) * w * (2*c),
    by have : 0 < c := (zero_lt_one.trans_le hc); positivity,?_⟩
  intro H Y hh hy S hS
  have hh' : 1 ≤ H := by linarith
  let n := ⌈scale c ε H Y⌉₊
  have hu : scale c ε H Y ≤ (n:ℝ) := Nat.le_ceil _
  have hc' := (scale_one (Y := Y) hc he hh').trans hu
  have hno : 1 ≤ n := Nat.one_le_cast.mp (hc.trans hc')
  have hN : D.N ≤ n := by exact_mod_cast hn.trans hc'
  obtain ⟨M,hM,hm⟩ := prime_batch n (by omega) d
  have ha : ∀ t ∈ S, ∃ p ∈ M, ¬p ∣ A.F t := by
    intro t ht
    apply prime_avoid (m := n) (A.nonzero t) (fun p h => (hm p h).1)
      (fun p h => (hm p h).2.1.le)
    rw [hM]
    exact prime_room A hh' he hc hcg hd' hu t (hS t ht).2.1
  have hb : S.card ≤ M.card * ((2^d*n+1) * w) := by
    apply D.chart.card_bound hP S M A.F A.residue A.res_le ha (fun p h => (hm p h).2.2)
    intro x hx hxs p hp hva hr
    have ht := hm p hp
    have hg' := comparison_gap hs hex hh' hy hc hg (p := p)
      (lt_of_le_of_lt hu (by exact_mod_cast ht.2.1))
    have hc' := hcomp x hx p ht.1 (hN.trans_lt ht.2.1) hva hr
    have hw : ∀ i, (2 + ε/8) * log (A.h (x i)) - log (A.W (x i)) ≤
        (2 + ε/8) * log (2*H) - log Y := by
      intro i
      obtain ⟨_,hi,hj⟩ := hS _ (hxs i)
      exact sub_le_sub
        (mul_le_mul_of_nonneg_left (log_le_log (A.h_pos _) hi.le) (by positivity))
        (log_le_log (by linarith) hj)
    apply not_le.mpr hg'
    exact hc'.trans (add_le_add_left (by
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
        sum_le_sum (s := univ) (fun i _ => hw i)) _)
  rw [hM] at hb
  have hb' : (S.card:ℝ) ≤ (d:ℝ) * (((2:ℝ)^d*n + 1) * w) := by exact_mod_cast hb
  calc
    _ ≤ (d:ℝ) * (((2:ℝ)^d*n + n) * w) :=
      hb'.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith : (2:ℝ)^d*n + 1 ≤ (2:ℝ)^d*n + n)
          (by positivity)) (by positivity))
    _ = (d:ℝ) * ((2:ℝ)^d + 1) * w * n := by ring
    _ ≤ (d:ℝ) * ((2:ℝ)^d + 1) * w * ((2*c) * (H ^ ε * (1 + H^2/Y))) :=
      mul_le_mul_of_nonneg_left (scale_upper hc he hh' hy) (by positivity)
    _ = _ := by ring

theorem dyadic (hv : Truncated pairs) (D : ∀ s : ℕ, 3 ≤ s → Blowups pairs A s) :
    Dyadic A.h A.W := by
  intro ε he
  obtain ⟨s,hs⟩ := exists_nat_gt (max (3:ℝ) ((4 + ε) / (3 * ε / 8)))
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hs
  have h₁ : 3 ≤ s := by exact_mod_cast ha.le
  apply (D s h₁).dyadic_at hv h₁ ε he
  linarith [(div_lt_iff₀ (by positivity : 0 < 3 * ε / 8)).mp hb]

end BeyondBox.BranchFactors
