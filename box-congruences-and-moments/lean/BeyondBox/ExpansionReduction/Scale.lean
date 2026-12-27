module

public import BeyondBox.ExpansionReduction.Base
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The plane input on a common scale and on a full difference set
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

open scoped Pointwise NNRat

variable {p k n d : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)} {ε M : ℝ}

/-- An independent nonempty input of bounded additive doubling. -/
def Small (A : Finset (ZMod p)) (k : ℕ) : Prop :=
  A.Nonempty ∧ (A+A).card ≤ k*A.card

/-- The proposed plane estimate in line 509 with uniform constants. -/
def PlaneInput : Prop :=
  ∀ (d k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)), Small A k → Small B k →
      PlaneEstimate p d A B
        (C * ((A.card:ℝ)*B.card)^δ * (1 + (A.card:ℝ)*B.card/p))

def scale (p n : ℕ) (ε : ℝ) : ℝ := (n:ℝ)^ε * (1 + (n:ℝ)^2/p)

lemma scale_ge (hn : 0 < n) (hε : 0 < ε) (p : ℕ) : 1 ≤ scale p n ε :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by exact_mod_cast hn) hε.le)
    (le_add_of_nonneg_right (by positivity))

/-- Budget for both the input and its full difference set. -/
def budget (k : ℕ) := 1 + k + k^2 + k^4

lemma Small.mono {l : ℕ} (h : Small A k) (hl : k ≤ l) : Small A l :=
  ⟨h.1, h.2.trans (Nat.mul_le_mul_right _ hl)⟩

lemma Small.growth (h : Small A k) (m : ℕ) :
    (m • A - m • A).card ≤ k^(m+m)*A.card := by
  have hr : ((A+A).card:ℚ≥0) / A.card ≤ k :=
    (div_le_iff₀ (by exact_mod_cast card_pos.mpr h.1 : (0:ℚ≥0) < A.card)).mpr
      (by exact_mod_cast h.2)
  have he := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add h.1 A m m
  have hh := he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by positivity) hr (m+m)) (by positivity))
  exact_mod_cast hh

lemma Small.difference_card (h : Small A k) :
    (A-A).card ≤ k^2 * A.card := by
  simpa only [one_nsmul] using h.growth 1

lemma Small.difference (h : Small A k) : Small (A-A) (budget k) := by
  obtain ⟨x,hx⟩ := h.1
  have hh : A.card ≤ (A-A).card :=
    card_le_card_of_injOn (fun a => a-x) (fun _ ha => sub_mem_sub ha hx)
      (fun _ _ _ _ he => by simpa using congrArg (fun z => z+x) he)
  refine ⟨⟨x-x,sub_mem_sub hx hx⟩, ?_⟩
  have hs : (A-A)+(A-A) ⊆ (A+A)-(A+A) := by
    intro t ht
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp ht
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hu
    obtain ⟨c,hc,d,hd,rfl⟩ := mem_sub.mp hv
    exact mem_sub.mpr ⟨a+c,add_mem_add ha hc,b+d,add_mem_add hb hd,by ring⟩
  have he : ((A+A)-(A+A)).card ≤ k^4 * A.card := by
    simpa only [two_nsmul] using h.growth 2
  exact (card_le_card hs).trans (he.trans (Nat.mul_le_mul (by unfold budget; omega) hh))

/-- Only the smaller family of rectangles with one side the prescribed scale is needed. -/
def Rectangles (d k : ℕ) (ε M : ℝ) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
    Small A (budget k) → Small B (budget k) →
    A.card ≤ budget k * n → B.card = n → PlaneEstimate p d A B (M * scale p n ε)

private lemma product_scale {C X J : ℝ} (hC : 0 < C) (hJ : 1 ≤ J)
    (hx : 0 ≤ X) (hX : X ≤ J*(n:ℝ)^2) (hε : 0 < ε) (p : ℕ) :
    C * X^(ε/2) * (1+X/p) ≤ C * J^(ε/2) * J * scale p n ε := by
  have hj := zero_le_one.trans hJ
  have hy : X^(ε/2) ≤ J^(ε/2) * (n:ℝ)^ε := by
    refine (Real.rpow_le_rpow hx hX (by positivity : 0 ≤ ε/2)).trans_eq ?_
    rw [Real.mul_rpow hj (by positivity), ← Real.rpow_natCast_mul (by positivity)]
    rw [show ((2:ℕ):ℝ) * (ε/2) = ε by push_cast; ring]
  have hz : 1+X/p ≤ J*(1+(n:ℝ)^2/p) := by
    rw [mul_add, mul_one, ← mul_div_assoc]
    exact add_le_add hJ (div_le_div_of_nonneg_right hX (by positivity))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hy hC.le) hz (by positivity)
    (by positivity)).trans_eq (by unfold scale; ring)

lemma rectangles_of_plane (pc : PlaneInput) (d k : ℕ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ Rectangles d k ε M := by
  obtain ⟨C,hC,hh⟩ := pc d (budget k) (ε/2) (by positivity)
  have hJ : (1:ℝ) ≤ budget k := by
    exact_mod_cast (show 1 ≤ budget k by unfold budget; omega)
  refine ⟨C * (budget k:ℝ)^(ε/2) * budget k, by positivity, ?_⟩
  intro p n hp A B ha hb hA hB F hi hs hf hd
  refine (hh p A B ha hb F hi hs hf hd).trans (product_scale hC hJ (by positivity) ?_ hε p)
  rw [hB, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)

end BeyondBox.ExpansionReduction
