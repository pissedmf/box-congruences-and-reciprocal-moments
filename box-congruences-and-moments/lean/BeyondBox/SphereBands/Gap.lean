module

public import BeyondBox.SphereBands.Projected

/-!
# The exact normalized maximum on the open of projected agreement
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereBands


variable {d k M t : ℕ} {m : Measurement d M} {X : Fin t → Fin d → ℤ}
    {w : Parameters k M} {T : Set (Normals k M)} {R L U : ℝ}

def normalizedDifference (m : Measurement d M) (R : ℝ) (X : Fin t → Fin d → ℤ)
    (w : Parameters k M) (p₀ : Fin t) (u : Fin t × Fin k) : ℝ :=
  |Measured m R (fun i => (w (u.2,i) : ℝ)) (X u.1) -
    Measured m R (fun i => (w (u.2,i) : ℝ)) (X p₀)| /
    (Real.sqrt (∑ i, (w (u.2,i) : ℝ)^2) * R)

def projectedGap (m : Measurement d M) (R : ℝ) (X : Fin t → Fin d → ℤ)
    (w : Parameters k M) (p₀ : Fin t) : ℝ :=
  (insert 0 (univ.image (normalizedDifference m R X w p₀))).max' (insert_nonempty ..)

theorem norm_positive (hw : Admissible T w L U) (j : Fin k) :
    0 < Real.sqrt (∑ i, (w (j,i) : ℝ)^2) := by
  obtain ⟨i, hi⟩ := hw.lower j
  have hp := lt_of_lt_of_le hw.positive hi
  exact Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_ne_zero (abs_pos.mp hp))
    (single_le_sum (f := fun l => (w (j,l) : ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ i)))

theorem firstGap_projected (hR : 0 < R) (hw : Admissible T w L U) (p₀ : Fin t) :
    FirstGap m R X w p₀ (projectedGap m R X w p₀) := by
  intro p j
  rw [mul_assoc]
  apply (div_le_iff₀ (mul_pos (norm_positive hw j) hR)).mp
  exact le_max' _ (normalizedDifference m R X w p₀ (p,j))
    (mem_insert_of_mem (mem_image_of_mem _ (mem_univ (p,j))))

theorem projectedGap_pos {g : ℝ} (G : Gap m R X w g) (hR : 0 < R)
    (hw : Admissible T w L U) (p₀ : Fin t) : 0 < projectedGap m R X w p₀ := by
  have h := G.first_upper hR hw (firstGap_projected hR hw p₀)
  linarith [G.positive]

theorem detected {p₀ : Fin t} (hR : 0 < R) (hw : Admissible T w L U)
    (h : 0 < projectedGap m R X w p₀) :
    Nonempty (Gap m R X w (projectedGap m R X w p₀)) := by
  have hm : projectedGap m R X w p₀ ∈
      insert 0 (univ.image (normalizedDifference m R X w p₀)) := max'_mem _ _
  obtain ⟨⟨p, j⟩, _, he⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left h.ne')
  refine ⟨⟨p, p₀, j, Real.sqrt (∑ i, (w (j,i) : ℝ)^2), Real.sqrt_nonneg _, ?_, h, ?_⟩⟩
  · exact (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm
  rw [mul_assoc]
  exact (div_eq_iff (mul_pos (norm_positive hw j) hR).ne').mp he |>.symm

/-- The actual maximum is positive on the principal open. The normal
height is the sum over primitive projective rows. -/
theorem projected_agreement (hd : d = k+2) (hk : 1 ≤ k) (v : EmptyBoundaryV)
    (h : ResolutionFamily m T) (t : ℕ) (ht : 3 ≤ t) :
    ∃ (F : ProductForm d k M t) (C : ℝ),
      ∀ (R L U : ℝ) (X : Fin t → Fin d → ℤ) (w : Parameters k M) (p₀ : Fin t),
        1 ≤ R → Common R X → Admissible T w L U → PrimitiveProduct X w →
        F.value X w ≠ 0 → 0 < projectedGap m R X w p₀ ∧
        ((k : ℝ) * ((t : ℝ)-1)-1) * (-Real.log (projectedGap m R X w p₀)) ≤
          ((k : ℝ)*t+3) * tupleHeight X + ((M : ℝ)+1) * normalHeight w + C := by
  obtain ⟨F, C, hf⟩ := projected_height hd hk v h t ht
  obtain ⟨A⟩ := h t ht
  refine ⟨A.chart.product F, C, ?_⟩
  intro R L U X w p₀ hR hx hw hr hn
  rw [ProductForm.product_value, mul_ne_zero_iff] at hn
  obtain ⟨P, _⟩ := A.lift R L U X w hR hx hw hn.1
  have hp := zero_lt_one.trans_le hR
  have hg := projectedGap_pos P.detector hp hw p₀
  exact ⟨hg, hf _ _ _ _ _ _ _ hR hg hx hw hr (firstGap_projected hp hw p₀) hn.2⟩

end BeyondBox.SphereBands
