module

public import BeyondBox.SphereRestriction.Sections
public import BeyondBox.SphereBands.Gap

/-!
# The normalized polynomial gap and projected heights
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open SphereBands

variable {b t : ℕ} {R L U : ℝ} {T : Set (Coeff b)}
  {X : Fin t → Fin 3 → ℤ} {w : Parameters 1 (coeffDim b)}

/-- The normalized difference before dividing by the natural width. -/
def rawDifference (R : ℝ) (X : Fin t → Fin 3 → ℤ) (w : Parameters 1 (coeffDim b))
    (q p : Fin t) : ℝ :=
  |rawValue w (X p) - rawValue w (X q)| / (Real.sqrt (∑ i, (w (0,i) : ℝ)^2) * R^b)

def polynomialGap (R : ℝ) (X : Fin t → Fin 3 → ℤ) (w : Parameters 1 (coeffDim b))
    (q : Fin t) : ℝ :=
  (insert 0 (univ.image (rawDifference R X w q))).max' (insert_nonempty ..)

theorem rawDifference_eq (hb : 1 ≤ b) (hR : 0 < R) (q : Fin t) (p : Fin t × Fin 1) :
    normalizedDifference (monomialMap b) R X w q p = rawDifference R X w q p.1 := by
  obtain ⟨p,j⟩ := p
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  unfold normalizedDifference rawDifference
  rw [measured_polynomial, measured_polynomial, ← sub_div, abs_div, abs_of_pos (pow_pos hR _),
    div_div, mul_left_comm, ← pow_succ, Nat.sub_add_cancel hb]
  rfl

theorem projectedGap_polynomial (hb : 1 ≤ b) (hR : 0 < R) (q : Fin t) :
    projectedGap (monomialMap b) R X w q = polynomialGap R X w q := by
  have him : univ.image (normalizedDifference (monomialMap b) R X w q) =
      univ.image (rawDifference R X w q) := by
    ext v
    constructor
    · intro hv
      obtain ⟨p,_,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨p.1, mem_univ _, (rawDifference_eq hb hR _ _).symm⟩
    · intro hv
      obtain ⟨p,_,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨(p,0), mem_univ _, rawDifference_eq hb hR _ _⟩
  unfold projectedGap polynomialGap
  simp only [him]

theorem polynomialGap_pos (hR : 0 < R) (hw : Admissible (single T) w L U)
    {q : Fin t} (hne : ∃ p, rawValue w (X p) ≠ rawValue w (X q)) :
    0 < polynomialGap R X w q := by
  obtain ⟨p,hp⟩ := hne
  have hg : 0 < rawDifference R X w q p := div_pos (abs_pos.mpr (sub_ne_zero.mpr hp))
    (mul_pos (norm_positive hw 0) (pow_pos hR _))
  exact hg.trans_le (le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ p))))

/-- Height comparison for the actual maximum with denominator
`‖w‖·R^b` on a fixed principal open, for primitive coordinates. -/
theorem polynomial_agreement (hb : 1 ≤ b) (v : EmptyBoundaryV)
    (h : ResolutionFamily (monomialMap b) (single T)) (ht : 3 ≤ t) :
    ∃ (F : ProductForm 3 1 (coeffDim b) t) (C : ℝ),
      ∀ (R L U : ℝ) (X : Fin t → Fin 3 → ℤ) (w : Parameters 1 (coeffDim b)) (q : Fin t),
        1 ≤ R → Common R X → Admissible (single T) w L U → PrimitiveProduct X w →
        F.value X w ≠ 0 → 0 < polynomialGap R X w q ∧
        ((t : ℝ)-2) * (-Real.log (polynomialGap R X w q)) ≤
          ((t : ℝ)+3) * tupleHeight X + ((coeffDim b : ℝ)+1) * normalHeight w + C := by
  obtain ⟨F,C,hF⟩ := projected_agreement rfl le_rfl v h t ht
  refine ⟨F,C,?_⟩
  intro R L U X w q hR hx hw hr hn
  have hh := hF R L U X w q hR hx hw hr hn
  rw [projectedGap_polynomial hb (zero_lt_one.trans_le hR)] at hh
  simpa only [Nat.cast_one, one_mul, sub_sub, one_add_one_eq_two] using hh

end BeyondBox.SphereRestriction
