module

public import BeyondBox.Statistics.Regroup

/-!
# Quantitative dilation estimate with a single marginal term
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Sieve PrimeBins ArithmeticFunction
open scoped ContDiff

namespace Size

variable {q δ C : ℝ}

variable {w m u v : ℕ} {W : Finset ℕ}

variable {X Y : ℕ} {s t : Finset ℕ} {p : ℕ × ℕ}

open Divisor BeyondBox.Pairs.Fourier

def separated (H : ℝ → ℂ) (G : ℕ → ℂ) (x : ℝ) (u v : ℕ) :=
  G (u*v) * H (x + log u)

theorem pointwise {H : ℝ → ℂ} {G : ℕ → ℂ} {J B : ℝ}
    (hs : ∀ y, ‖H y‖ ≤ B) (hg : ∀ n, ‖G n‖ ≤ J) {x : ℝ}
    (hx : scopedTo (separated H G x) X X) (W : Finset ℕ) :
    ‖evaluate W (separated H G x)‖ ≤ (box W X X).card * (J * B) := by
  rw [regroup W hx]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p _ => ?_
  rw [separated,norm_mul]
  exact mul_le_mul (hg _) (hs _) (norm_nonneg _) ((norm_nonneg _).trans (hg 0))

theorem main {F : ℝ → ℂ} (b : ℝ) (h : Mertens) (hs : HasCompactSupport F)
    (hd : ContDiff ℝ ∞ F) (hc : 0 ≤ C) (hδ : 0 < δ) {J : ℝ} (hj : 0 ≤ J) :
    ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧
      ∀ᶠ q : ℝ in atTop, ∀ ⦃W⦄, uniform W q δ C →
      ∀ ⦃G : ℕ → ℂ⦄, (∀ n, ‖G n‖ ≤ J) → ∀ x X,
      scopedTo (separated (translate F b) G x) X X →
      ‖evaluate W (separated (translate F b) G x)‖ ≤
        K * N q * exp (-72*q) + B * (badRegion q W X).card := by
  obtain ⟨K,hK,hk⟩ := bound h b hs hd hc hδ hj
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuous hd.continuous
  have hp : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have ht (y) : ‖translate F b y‖ ≤ A+A :=
    (norm_sub_le _ _).trans (add_le_add (hA _) (hA _))
  refine ⟨K + 2*C*(J * (A+A)),2*(J*(A+A)),by positivity,by positivity,?_⟩
  filter_upwards [hk,loss h hδ hc] with q hq hl
  intro W hw G hg x X hx
  let f := separated (translate F b) G x
  have hs' : kept q W ⊆ W := filter_subset _ _
  have he : evaluate W f = evaluate (W \ kept q W) f + evaluate (kept q W) f :=
    (sum_sdiff hs').symm
  have hh : ‖evaluate (kept q W) f‖ ≤ K * N q * exp (-72*q) := by
    unfold f separated
    rw [join]
    exact (norm_sum_le _ _).trans (hq hw (fun w _ => hg w) x)
  have ha := (pointwise ht hg hx (W \ kept q W)).trans
    (mul_le_mul_of_nonneg_right (hl hw X) (by positivity))
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add ha hh).trans_eq (by ring))

end Size

end BeyondBox.Pairs
