module

public import BeyondBox.MarkedComparison.PrimePiece

/-!
# Summing the ordinary prime intervals over residual tuples and cells
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {ι δ κ ζ γ : Type*} [Fintype ι] [Fintype κ]

/-- A disjoint dyadic subdivision with a maximal progression input on each piece. -/
structure Division (P : Finset ℕ) (δ : Type*) (s : ℤ) (X w j : ℕ) (B : ℝ) where
  pieces : Finset δ
  select : δ → Finset ℕ
  base : δ → ℕ
  cover : P = pieces.biUnion select
  disjoint : (pieces : Set δ).PairwiseDisjoint select
  positive : ∀ r ∈ pieces, 0 < base r
  prime : ∀ r ∈ pieces, ∀ q ∈ select r, q.Prime ∧ w < q ∧ base r < q ∧ q ≤ 2*base r
  bv : ∀ r ∈ pieces, MaximalBV (select r) s (base r) X w j B

theorem sift_to_integer {H : Finset ℕ} {Z : Finset ζ} {g : ζ → ℕ}
    {f : ζ → κ → ℕ} {X w j : ℕ} {B F : ℝ} {s : ℤ} {C : ζ → Finset γ}
    {a b : ζ → γ → ℕ} {P : Option ι → Finset ℕ}
    (hinj : Set.InjOn f Z) (hf : ∀ z ∈ Z, ∏ i, f z i = g z)
    (hg : ∀ z ∈ Z, g z ∈ H) (hH : ∀ h ∈ H, 0 < h)
    (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hC : ∀ z ∈ Z, ((C z).card : ℝ) ≤ F)
    (hX : 0 < X) (hσ : 0 < s.natAbs) (hσw : s.natAbs ≤ w)
    (hδ : displacement w (X*s.natAbs) ≤ 1/2)
    (hP : ∀ i q, q ∈ P (some i) → 0 < q)
    (hc : ∀ z ∈ Z, ∀ c ∈ C z, b z c * g z ≤ X)
    (D : Division (P none) δ s X w j B) :
    ∑ z ∈ Z, ∑ c ∈ C z,
      |∑ p ∈ cell (Fintype.piFinset P) (a z c) (b z c),
        sieveGap w s ((∏ i, p i) * g z)| ≤
      D.pieces.card * ((X : ℝ) * (1 + Real.log X) ^ Fintype.card κ * F * unitError w j X s B *
        ∏ i, ∑ q ∈ P (some i), (q : ℝ)⁻¹) := by
  let e (z : ζ) (c : γ) (u : ι → ℕ) (r : δ) :=
    |∑ q ∈ subcell (D.select r) (∏ i, u i) (a z c) (b z c),
      sieveGap w s ((∏ i, u i) * g z * q)|
  calc
    _ ≤ ∑ z ∈ Z, ∑ c ∈ C z, ∑ u ∈ rest P, ∑ r ∈ D.pieces, e z c u r := by
      refine sum_le_sum fun z _ => sum_le_sum fun c _ => ?_
      rw [split_cell P (a z c) (b z c) (g z) (sieveGap w s)]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
      rw [split_piece (P none) D.pieces D.select D.cover D.disjoint]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ D.pieces, ∑ u ∈ rest P, ∑ z ∈ Z, ∑ c ∈ C z, e z c u r := by
      rw [sum_comm (s := D.pieces)]
      simp_rw [sum_comm (s := C _) (t := rest P)]
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      simp_rw [sum_comm (s := C _) (t := D.pieces)]
      rw [sum_comm]
    _ ≤ _ := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun r hr => ?_
      rw [← reciprocal_factors (fun i => P (some i)), mul_sum]
      refine sum_le_sum fun u hu => ?_
      have hm : 0 < ∏ i, u i := prod_pos fun i _ => hP i _ (Fintype.mem_piFinset.mp hu i)
      exact prime_piece hinj hf hg hH hm (D.positive r hr) hB hF hC hX hσ hσw hδ
        (D.prime r hr) hc (D.bv r hr)

end BeyondBox.MarkedComparison
