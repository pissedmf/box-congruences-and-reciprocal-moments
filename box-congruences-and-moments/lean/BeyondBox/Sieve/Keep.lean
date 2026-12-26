module

public import BeyondBox.Sieve.Typical

/-!
# The dilation estimate on all retained products in a distributed set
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

open BeyondBox.Pairs.Fourier Divisor

def kept (q : ℝ) (W : Finset ℕ) := W.filter (Keep q)

theorem by_class (h : Mertens) (hc : 0 ≤ C) (hq : 20 ≤ q)
    (hb : 30000*q*Y q + order q*Y q + 9998*q ≤ δ*L q) (hw : uniform W q δ C)
    (hm : m ∈ (kept q W).image (part q)) :
    (((kept q W).filter (fun w => part q w = m)).card:ℝ) ≤
      sieveConstant C * N q / m * exp (-9998*q) := by
  obtain ⟨w,hw',rfl⟩ := mem_image.mp hm
  have ht : (kept q W).filter (fun u => part q u = part q w) ⊆ avoid W (medium q) (part q w) := by
    intro u hu
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    obtain ⟨hW,hu'⟩ := mem_filter.mp hu
    rw [← he]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hW,whole _ _⟩,hu'.clean.avoids hu'.nz⟩
  have hk : Keep q w := (mem_filter.mp hw').2
  exact (Nat.cast_le.mpr (card_le_card ht)).trans (sieve h hc hq hb hw (hk.normal (by linarith)))

theorem bound (h : Mertens) {F : ℝ → ℂ} (b : ℝ) (hs : HasCompactSupport F)
    (hd : ContDiff ℝ ∞ F) (hc : 0 ≤ C) (hδ : 0 < δ) {J : ℝ} (hj : 0 ≤ J) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ q : ℝ in atTop, ∀ ⦃W : Finset ℕ⦄, uniform W q δ C →
      ∀ ⦃G : ℕ → ℂ⦄, (∀ w ∈ W, ‖G w‖ ≤ J) → ∀ x : ℝ,
      ∑ w ∈ kept q W, ‖G w * value (translate F b) w x‖ ≤ K * N q * exp (-72*q) := by
  obtain ⟨K,hK,hk⟩ := retained h b hs hd
  have ha : 0 ≤ sieveConstant C := by unfold sieveConstant; positivity
  refine ⟨sieveConstant C * J * K,by positivity,?_⟩
  filter_upwards [hk,budget hδ,eventually_ge_atTop (20:ℝ)] with q hh hb hq
  intro W hw G hg x
  have he (w) (hw' : w ∈ kept q W) : Good q w (part q w) :=
    Keep.good (mem_filter.mp hw').2 (by linarith)
  have hN : 0 < N q := exp_pos _
  refine (hh he (fun w h => hg _ (mem_filter.mp h).1) hj (mul_nonneg ha hN.le)
    (fun m hm => by_class h hc hq hb hw hm) x).trans_eq ?_
  ring

end Size

end BeyondBox.Pairs
