module

public import BeyondBox.Specialization.Chart

/-!
# Transfer with uniform choice of the upper exponent

A small algebraic point on the permissible open is the arithmetic
input. This module turns that point into a new system and proves
the volume bound from the remaining geometric input.
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.Specialization.Chart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D K : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Fintype (K i)]
  {p : ℕ} [Fact p.Prime]

def cutoff (d : ℕ) := 5 + 2*d

def exponentBound (n d e : ℕ) := upperExp n (cutoff d) e

theorem exponent_pos {n : ℕ} (hn : 0 < n) (d e : ℕ) : (0 : ℝ) < exponentBound n d e := by
  unfold exponentBound upperExp lengthExp
  positivity

theorem charge_lower {q M d : ℕ} (hd : 0 < d) (hm : 1 ≤ M) (h : M^cutoff d < q) :
    (M : ℝ) ≤ (q : ℝ)^(1/(2*(d : ℝ))) := by
  have hl : (M : ℝ)^(2*d) ≤ q := by
    exact_mod_cast (pow_le_pow_right₀ hm (show 2*d ≤ cutoff d by unfold cutoff; omega)).trans h.le
  have hx := Real.rpow_le_rpow (by positivity) hl
    (by positivity : (0:ℝ) ≤ 1/(2*(d : ℝ)))
  rw [← Real.rpow_natCast_mul (by positivity), Nat.cast_mul,Nat.cast_ofNat,
    mul_one_div_cancel (by positivity), Real.rpow_one] at hx
  exact hx

/-- Construct the point for each fixed test degree. The primitive
element format n,e is chosen before that degree. -/
def Lift (G : Chart K) (D : ι → Type*) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (n e : ℕ) : Prop :=
  ∀ k : ℕ, ∃ m B : ℝ, 0 < B ∧ ∀ (p : ℕ) [Fact p.Prime] (s : ∀ i, Widths (D i)),
    m < volumeOf s → volumeOf s ^ B < (p : ℝ) →
    ∀ (a : Maps D K p) (E : Finset (Digits D)), E ⊆ productGrid s →
      G.Realizes (ZMod p) s a E k → G.Small s a E k n e

variable {G : Chart K} {n e d : ℕ}

omit [∀ i, Fintype (K i)] in
theorem replacement (hd : 0 < d) (h : G.Lift D n e) :
    Replacement D G.family d (exponentBound n d e) := by
  intro k
  obtain ⟨m,B,hB,hk⟩ := h k
  refine ⟨max m (4 + 16*(n : ℝ)^2),B,le_trans (by positivity) (le_max_right _ _),hB,?_⟩
  intro p hp s hM hP a b R hR E hs hr
  obtain ⟨c,rfl⟩ := hR
  obtain ⟨f,N,hN,hNN,hf,hf₁,hf₂,hf₃,hreal⟩ :=
    hk p s ((le_max_left _ _).trans_lt hM) hP a E hs (original hr)
  have hm := (le_max_right _ _).trans_lt hM
  unfold volumeOf at hm
  have h₁ : 4 ≤ (productGrid s).card := by
    exact_mod_cast (by nlinarith : (4:ℝ) ≤ (productGrid s).card)
  have h₂ : 16*n^2 ≤ (productGrid s).card := by
    exact_mod_cast (by linarith : 16*(n : ℝ)^2 ≤ (productGrid s).card)
  obtain ⟨q,hq,hlo,hhi,⟨g⟩⟩ :=
    reduce_model h₁ h₂ (show 4 < cutoff d by unfold cutoff; omega) hN hNN hf hf₁ hf₂ hf₃
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨q,this,charge_lower hd (by omega) hlo,?_,reduce g hreal⟩
  rw [Real.rpow_natCast]
  unfold volumeOf exponentBound
  exact_mod_cast hhi

theorem comparison {Λ : Finset (ι → ℕ)} {ε : ℝ}
    (hd : Degree Λ d) (hm : Decreasing G.family) (hg : PrimeInput D G.family Λ d)
    (hn : 0 < n) (hl : G.Lift D n e) (he : 0 < ε) :
    ∃ (k : ℕ) (A : ℝ), 0 ≤ A ∧ GridEstimate D G.family Λ ε k A (fun _ _ => True) :=
  volume hd hm hg (exponent_pos hn d e) (replacement hd.1 hl) he

end BeyondBox.Specialization.Chart
