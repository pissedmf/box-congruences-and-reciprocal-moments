module

public import BeyondBox.Sparse.Loss

/-!
# Endpoint transfer for arbitrary measured grids

The input has strict rational weights and a determinant bound on every
section. The output allows arbitrary real admissible weights, arbitrary
widths and repeated measurements. The prime loss remains explicit.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.Sparse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D K : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Fintype (K i)]
  {p : ℕ} [Fact p.Prime]

def exponent (D : ι → Type*) [∀ i, Fintype (D i)] :=
  ∑ i, power (Fintype.card (D i))

def factor (D : ι → Type*) [∀ i, Fintype (D i)] :=
  ∏ i, Cut.threshold (Fintype.card (D i)) (Fintype.card (D i))

def measured (K : ι → Type*) [∀ i, Fintype (K i)] := ∑ i, (Fintype.card (K i) : ℝ)

def volumeOf (s : ∀ i, Widths (D i)) := ((productGrid s).card : ℝ)

def flatProduct (s : ∀ i, Widths (D i)) (a : Maps D K p) (θ : ι → ℝ) :=
  ∏ i, phi (s i).grid (a i) (θ i)

theorem volume_eq (s : ∀ i, Widths (D i)) :
    volumeOf s = ∏ i, ((s i).grid.card : ℝ) := by
  rw [volumeOf, productGrid, Fintype.card_piFinset, Nat.cast_prod]

theorem volume_pos (s : ∀ i, Widths (D i)) : 1 ≤ volumeOf s := by
  rw [volume_eq]
  exact one_le_prod₀ fun i _ => Nat.one_le_cast.mpr (s i).grid_nonempty.card_pos

theorem part_le (s : ∀ i, Widths (D i)) (i : ι) :
    ((s i).grid.card : ℝ) ≤ volumeOf s := by
  unfold volumeOf productGrid
  rw [Fintype.card_piFinset]
  exact Nat.cast_le.mpr (single_le_prod (f := fun j => (s j).grid.card) (fun j _ => (s j).grid_nonempty.card_pos) (mem_univ i))

omit [DecidableEq ι] in
theorem flat_one (s : ∀ i, Widths (D i)) (a : Maps D K p) (θ : ι → ℝ) :
    1 ≤ flatProduct s a θ :=
  one_le_prod₀ fun i _ => one_le_phi (s i).grid_nonempty _ _

omit [DecidableEq ι] in
theorem factor_one (D : ι → Type*) [∀ i, Fintype (D i)] : 1 ≤ factor D :=
  one_le_prod₀ fun _ _ => Cut.threshold_one _ _

theorem perturbed (s : ∀ i, Widths (D i)) (a : Maps D K p)
    {θ v : ι → ℝ} {δ : ℝ} (hs : ∀ i, 0 ≤ v i) (hd : 0 ≤ δ)
    (ht : ∀ i, θ i ≤ v i + δ) :
    (∏ i, Widths.loss (Fintype.card (D i)) (power (Fintype.card (D i)))
      (phi (s i).grid (a i) (v i))) ≤
      factor D * (1 + Real.log (volumeOf s)) ^ exponent D *
        (p : ℝ) ^ (measured K * δ) * flatProduct s a θ := by
  have hn (i : ι) : 0 ≤ Widths.loss (Fintype.card (D i)) (power (Fintype.card (D i)))
      (phi (s i).grid (a i) (v i)) :=
    mul_nonneg (zero_le_one.trans (Cut.threshold_one _ _))
      (zero_le_one.trans (Cut.cost_one _ (one_le_phi (s i).grid_nonempty _ _)))
  refine (prod_le_prod₀ (fun i _ => hn i)
    (fun i _ => one_block (s i) (a i) (hs i) hd (ht i) (part_le s i) _)).trans_eq ?_
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib,
    prod_pow_eq_pow_sum, ← Real.rpow_sum_of_pos hp, ← sum_mul]
  rfl

/-- A finite family of rational tests. Supplying these is enough to obtain
the estimate for every point of the real weight polytope. -/
def StrictTests (a : Maps D K p) (Λ : Finset (ι → ℕ)) (d N : ℕ)
    (R : Values K p → Prop) (B : ℝ) : Prop :=
  ∀ v : ι → Fin (N+1),
    (∀ e ∈ Λ, ∑ i, e i * net d N v i ≤ 1 - 1/(2*(N : ℝ))) →
      Normalized a (net d N v) R B

theorem endpoint {a : Maps D K p} {Λ : Finset (ι → ℕ)} {d N : ℕ}
    {R : Values K p → Prop} {B ε : ℝ}
    (hd : 0 < d) (hn : 1 < N) (hb : 0 ≤ B) (he : 0 < ε)
    (hdg : ∀ e ∈ Λ, ∑ i, e i ≤ d) (hu : ∀ i, Pi.single i 1 ∈ Λ)
    (tests : StrictTests a Λ d N R B) {θ : ι → ℝ} (ha : Admissible Λ θ)
    (s : ∀ i, Widths (D i)) (b : Values K p) (E : Finset (Digits D))
    (hs : E ⊆ productGrid s) (hr : ∀ x ∈ E, R (observe a b x)) :
    (E.card : ℝ) ≤ B * factor D * logConstant (exponent D) ε *
      volumeOf s ^ ε * (p : ℝ)^(measured K * (2/N)) * flatProduct s a θ := by
  obtain ⟨v,hv,hv'⟩ := exists_net hd hn hdg ha (unit_cap hu ha)
  have hp (i : ι) := (net_positive hd hn v i).le
  have h₁ := blocks hp hb (tests v hv') s b E hs hr
  have h₂ := perturbed s a hp (by positivity : (0:ℝ) ≤ 2/N) hv
  refine (h₁.trans (mul_le_mul_of_nonneg_left h₂ hb)).trans ?_
  have hpos := zero_le_one.trans (factor_one D)
  have hf := zero_le_one.trans (flat_one s a θ)
  have ha' := absorb (volume_pos s) he (exponent D)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha' hpos)
      (by positivity : 0 ≤ (p : ℝ)^(measured K * (2/N)))) hf) hb).trans_eq ?_
  ring

end BeyondBox.Sparse
