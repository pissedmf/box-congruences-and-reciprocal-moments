module

public import BeyondBox.MarkedComparison.PrimeSift
public import BeyondBox.MarkedComparison.Dyadic

/-!
# A complete comparison on a marked list, set of bands and residual chart
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {ι δ κ ζ γ : Type*} [Fintype ι] [Fintype κ]

/-- A residual chart for one fixed choice of coordinate, list, and set of
marked bands. L and R are integer cuts for the marked multiplier m. -/
structure Chart (ι κ ζ γ : Type*) [Fintype ι] [Fintype κ] where
  P : Option ι → Finset ℕ
  H : Finset ℕ
  Z : Finset ζ
  f : ζ → κ → ℕ
  g : ζ → ℕ
  C : ζ → Finset γ
  L : ζ → γ → ℕ
  R : ζ → γ → ℕ
  hpos : ∀ h ∈ H, 0 < h
  hinj : Set.InjOn f Z
  hf : ∀ z ∈ Z, ∏ i, f z i = g z
  hg : ∀ z ∈ Z, g z ∈ H
  prime : ∀ i p, p ∈ P i → p.Prime
  hab : ∀ z ∈ Z, ∀ c ∈ C z, L z c ≤ R z c

namespace Chart

variable (T : Chart ι κ ζ γ)

def multipliers := Fintype.piFinset T.P

def total (z : ζ) (p : Option ι → ℕ) := (∏ i, p i) * T.g z

def values (z : ζ) (c : γ) := cell T.multipliers (T.L z c) (T.R z c)

def discrepancy (D : ℕ → ℝ) : ℝ :=
  ∑ z ∈ T.Z, ∑ c ∈ T.C z, |∑ p ∈ T.values z c, D (T.total z p)|

def reciprocal (P : Option ι → Finset ℕ) : ℝ := ∏ i, ∑ q ∈ P i, (q : ℝ)⁻¹

def firstCost (X : ℕ) (F B E A : ℝ) : ℝ :=
  F * (4 * (1 + Real.log (period (Fintype.card (Option ι)) X)) *
    (A * E + (X : ℝ) * (1 + Real.log X) ^ (Fintype.card κ ^ 2) * B * reciprocal T.P / A))

def secondCost (s : ℤ) (w j X R : ℕ) (F B : ℝ) : ℝ :=
  R * ((X : ℝ) * (1 + Real.log X) ^ Fintype.card κ * F * unitError w j X s B *
    ∏ i, ∑ q ∈ T.P (some i), (q : ℝ)⁻¹)

theorem first {X : ℕ} {F B E A : ℝ} {D : ℕ → ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hC : ∀ z ∈ T.Z, ((T.C z).card : ℝ) ≤ F)
    (hX : ∀ p ∈ T.multipliers, ∏ i, p i ≤ X)
    (hc : ∀ z ∈ T.Z, ∀ c ∈ T.C z, T.R z c * T.g z ≤ X)
    (hD : ∀ n, |D n| ≤ B) (hsupp : ∀ n, X < n → D n = 0)
    (hh : Hughes T.H T.multipliers (fun h p => D ((∏ i, p i)*h)) E) :
    T.discrepancy D ≤ T.firstCost X F B E A := by
  have hp (p : Option ι → ℕ) (h : p ∈ T.multipliers) (i : Option ι) :=
    (T.prime i (p i) (Fintype.mem_piFinset.mp h i)).pos
  have hW := moment_bound (D := fun h p => D ((∏ i, p i)*h)) (X := X)
    T.hinj T.hf T.hpos hp hB (fun _ _ _ _ => hD _) (fun _ _ _ _ => hsupp _)
  unfold multipliers at hW
  rw [reciprocal_factors T.P] at hW
  have hcut (z : ζ) (hz : z ∈ T.Z) (c : γ) (hcz : c ∈ T.C z) :=
    And.intro (T.hab z hz c hcz) ((Nat.le_mul_of_pos_right _ (T.hpos _ (T.hg z hz))).trans
      (hc z hz c hcz))
  exact hh.localized T.hg hA hW hp hX hF hC hcut

/-- Total error on the residual chart. D may be cut off to the dyadic cover.
Only its values on actual cells need to agree with the weight difference. -/
theorem compare {X w j : ℕ} {s : ℤ} {F B U E A : ℝ} {D μ : ℕ → ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hF : 0 ≤ F) (hU : 0 ≤ U)
    (hC : ∀ z ∈ T.Z, ((T.C z).card : ℝ) ≤ F)
    (hX : ∀ p ∈ T.multipliers, ∏ i, p i ≤ X)
    (hc : ∀ z ∈ T.Z, ∀ c ∈ T.C z, T.R z c * T.g z ≤ X)
    (hD : ∀ n, |D n| ≤ B) (hsupp : ∀ n, X < n → D n = 0)
    (hh : Hughes T.H T.multipliers (fun h p => D ((∏ i, p i)*h)) E)
    (hshift : ∀ z ∈ T.Z, ∀ c ∈ T.C z, ∀ p ∈ T.values z c,
      D (T.total z p) = μ (T.total z p) - sift (small w) s (T.total z p))
    (hN : 0 < X) (hσ : 0 < s.natAbs) (hσw : s.natAbs ≤ w)
    (hδ : displacement w (X*s.natAbs) ≤ 1/2)
    (V : Division (T.P none) δ s X w j U) :
    T.discrepancy (fun n => μ n - integerWeight s n) ≤
      T.firstCost X F B E A + T.secondCost s w j X V.pieces.card F U := by
  have hp (i : ι) (q : ℕ) (h : q ∈ T.P (some i)) := (T.prime _ q h).pos
  have ht : T.discrepancy (sieveGap w s) ≤ T.secondCost s w j X V.pieces.card F U :=
    sift_to_integer T.hinj T.hf T.hg T.hpos hU hF hC hN hσ hσw hδ hp hc V
  refine le_trans ?_ (add_le_add (T.first hA hB hF hC hX hc hD hsupp hh) ht)
  unfold discrepancy
  rw [← sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun c hcz => ?_
  refine le_trans (le_of_eq (congrArg abs ?_)) (abs_add_le _ _)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p hp' => ?_
  rw [hshift z hz c hcz p hp', sieveGap]
  ring

end Chart

end BeyondBox.MarkedComparison
