module

public import BeyondBox.HyperTranslate.Price
public import BeyondBox.HyperTranslate.Assembly

/-!
# Translation variance for a progression of target residues
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.HyperTranslate

open HyperCompletion
open Pairs.Targets (char unit)

variable {q Q H K : ℕ} {a : ℤ} {L : ℕ → ℝ}

def varLoss (L : ℕ → ℝ) (q : ℕ) :=
  (q.divisors.card:ℝ)^2 * (3+loss L q)

theorem varLoss_subpower (hl : Subpower L) : Subpower (varLoss L) :=
  (subpower_tau.pow 2).mul ((Subpower.const (c:=3) (by norm_num)).add (subpower_loss hl))

theorem variance_from_spectral [NeZero q] (hl : Subpower L) (hq : 1 < q)
    (ha : IsCoprime a (q:ℤ)) (hk : 0 < K)
    {V : ℝ} (hv : 0 ≤ V)
    (h : ∀ (Q : ℕ) [NeZero Q], 1 < Q → Q ∣ q → IsCoprime a (Q:ℤ) →
      spectral a Q H K 2 ≤ (3+loss L q) * ((Q:ℝ)^2 * V)) :
    second a q H K / (q:ℝ)^2 ≤ varLoss L q * (V/(q:ℝ)^2) := by
  have hp := (subpower_loss hl).pos hq.le
  rw [varLoss, ← mul_div_assoc, mul_assoc]
  refine div_le_div_of_nonneg_right (second_le hq ha hk (by positivity) ?_) (by positivity)
  intro d
  rw [mul_left_comm]
  exact h d.val (conductor_lt d) (conductor_dvd d)
    (ha.of_isCoprime_of_dvd_right (by exact_mod_cast conductor_dvd d))

theorem unconditional_variance (hl : Subpower L) (h : ShortBound L errorWeil)
    (hw : PointBound) (hq : 1 < q) (ha : IsCoprime a (q:ℤ)) (hh : 0 < H)
    (hk : 0 < K) (hkq : K ≤ q) :
    second a q H K / (q:ℝ)^2 ≤ varLoss L q *
      ((H:ℝ)^2/(q*K) + (H:ℝ)^(10/3:ℝ)/q^2 + (H:ℝ)^4/(q^2*K^2)) := by
  have : NeZero q := ⟨by omega⟩
  have he : 0 ≤ axisPrice q H K + (H:ℝ)^(10/3:ℝ) := by unfold axisPrice; positivity
  refine le_trans (variance_from_spectral (H:=H) hl hq ha hk he ?_) ?_
  · intro Q _ h1 hd ha'
    refine (unconditional_spectral hl h hw h1 (Nat.le_of_dvd hq.le hd) ha' hk hkq hh).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)
  · unfold axisPrice
    exact le_of_eq (by field_simp; ring)

theorem conditional_variance (hl : Subpower L) (h : ShortBound L errorBH)
    (hq : 1 < q) (ha : IsCoprime a (q:ℤ)) (H : ℕ)
    (hk : 0 < K) (hkq : K ≤ q) :
    second a q H K / (q:ℝ)^2 ≤ varLoss L q *
      ((H:ℝ)^2/(q*K) + (H:ℝ)^3/q^2 + (H:ℝ)^4/(q^2*K^2)) := by
  have : NeZero q := ⟨by omega⟩
  have he : 0 ≤ (H:ℝ)^2*q/K + ((H:ℝ)^3 + (H:ℝ)^4/K^2) := by positivity
  refine le_trans (variance_from_spectral (H:=H) hl hq ha hk he ?_) ?_
  · intro Q _ h1 hd ha'
    refine (conditional_spectral hl h h1 (Nat.le_of_dvd hq.le hd) ha' hk hkq H _
      (common_cube Q H) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)
  · exact le_of_eq (by field_simp; ring)

theorem prime_variance (hl : Subpower L) (h : ShortBound L errorWeil)
    (hq : Nat.Prime q) (ha : IsCoprime a (q:ℤ)) (hH : H ≤ q)
    (hk : 0 < K) (hkq : K < q) :
    second a q H K / (q:ℝ)^2 ≤ varLoss L q *
      ((H:ℝ)^2/(q*K) + (H:ℝ)^4/((q:ℝ)^2*√q)) := by
  have hp := hq.pos
  have : NeZero q := ⟨hp.ne'⟩
  have he : 0 ≤ (H:ℝ)^2*q/K + (H:ℝ)^4/√q := by positivity
  refine le_trans (variance_from_spectral (H:=H) hl hq.one_lt ha hk he ?_) ?_
  · intro Q _ h1 hd ha'
    have hQ := (hq.eq_one_or_self_of_dvd Q hd).resolve_left (by omega)
    subst Q
    exact prime_weil hl h hq ha' hk hkq hH
  · exact le_of_eq (by field_simp)

end BeyondBox.HyperTranslate
