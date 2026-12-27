module

public import BeyondBox.SphereBands.Heights
public import BeyondBox.SphereBands.Primitive

/-!
# The fixed-pair inequality with the exact projective heights
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereBands


open BoxMoments.Geometry

variable {d k M t : ℕ} {m : Measurement d M} {T : Set (Normals k M)}

def FirstGap (m : Measurement d M) (R : ℝ) (X : Fin t → Fin d → ℤ)
    (w : Parameters k M) (p₀ : Fin t) (δ : ℝ) : Prop :=
  ∀ p j, |Measured m R (fun i => (w (j,i) : ℝ)) (X p) -
    Measured m R (fun i => (w (j,i) : ℝ)) (X p₀)| ≤
      δ * Real.sqrt (∑ i, (w (j,i) : ℝ)^2) * R

theorem Gap.first_upper {R L U δ g : ℝ} {X : Fin t → Fin d → ℤ} {w : Parameters k M}
    {p₀ : Fin t} (G : Gap m R X w g) (hR : 0 < R) (hw : Admissible T w L U)
    (h : FirstGap m R X w p₀ δ) : g ≤ 2*δ := by
  obtain ⟨i, hi⟩ := hw.lower G.j
  have h' := (single_le_sum (f := fun l => (w (G.j,l) : ℝ)^2)
    (fun l _ => sq_nonneg _) (mem_univ i)).trans_eq G.norm_sq
  have hn : 0 < G.norm :=
    lt_of_lt_of_le hw.positive (hi.trans (le_of_sq_le_sq (by rwa [sq_abs]) G.nonneg))
  apply le_of_mul_le_mul_right _ hn
  apply le_of_mul_le_mul_right _ hR
  rw [G.attains]
  apply (abs_sub_le _ (Measured m R (fun i => (w (G.j,i) : ℝ)) (X p₀)) _).trans
  rw [abs_sub_comm (Measured _ _ _ (X p₀))]
  apply (add_le_add (h G.p G.j) (h G.q G.j)).trans
  rw [G.norm_sq, Real.sqrt_sq hn.le]
  exact le_of_eq (by ring)

theorem Lift.upper_primitive {Y : FixedPair} {B C R C₀ : ℝ} {I : Inverse d k M t}
    {X : Fin t → Fin d → ℤ} {w : Parameters k M} {η : ℚ}
    (P : Lift Y m I C R X w) (hd : d = k+2)
    (hη : 0 < (η : ℝ)) (hηB : (η : ℝ)*B ≤ 1)
    (hi : I.height X w ≤ B * (tupleHeight X + normalHeight w) + B)
    (hv : Y.hKD P.y ≤ (η : ℝ)*Y.hA P.y + C₀) :
    P.hF ≤ ((k : ℝ)*t+3) * tupleHeight X + ((M : ℝ)+1) * normalHeight w +
      (C₀ + (η : ℝ)*(B+C) + C) := by
  have hlog := add_nonneg (tupleHeight_nonneg X) (normalHeight_nonneg w)
  have ha : (η : ℝ) * Y.hA P.y ≤ tupleHeight X + normalHeight w + (η : ℝ)*(B+C) := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp P.ample).2 hη.le,
      mul_le_mul_of_nonneg_left hi hη.le, mul_le_mul_of_nonneg_right hηB hlog]
  have hc := (abs_le.mp P.canonical).1
  rw [adjunction hd] at hc
  push_cast at hc
  linarith only [ha, hc, hv]

/-- Projected agreement with the actual primitive heights, using the
maximum of differences from the distinguished site only. A factor of
two in the comparison of the two gap conventions is absorbed in C. -/
theorem projected_height (hd : d = k+2) (hk : 1 ≤ k) (v : EmptyBoundaryV)
    (h : ResolutionFamily m T) (t : ℕ) (ht : 3 ≤ t) :
    ∃ (F : ProductForm d k M t) (C : ℝ),
      ∀ (R L U δ : ℝ) (X : Fin t → Fin d → ℤ) (w : Parameters k M) (p₀ : Fin t),
        1 ≤ R → 0 < δ → Common R X → Admissible T w L U → PrimitiveProduct X w →
        FirstGap m R X w p₀ δ → F.value X w ≠ 0 →
        ((k : ℝ) * ((t : ℝ)-1)-1) * (-Real.log δ) ≤
          ((k : ℝ)*t+3) * tupleHeight X + ((M : ℝ)+1) * normalHeight w + C := by
  obtain ⟨A⟩ := h t ht
  obtain ⟨B, hb, hI⟩ := A.inverse.bound_primitive
  obtain ⟨η, hη, hη'⟩ := exists_rat_btwn (show 0 < 1/B by positivity)
  have hηB := ((lt_div_iff₀ hb).mp hη').le
  have hv := v A.Y A.empty A.contacts A.compatible
  obtain ⟨Z, hZ, hp, C₀, hv'⟩ := hv η (by exact_mod_cast hη)
  obtain ⟨F, hF⟩ := A.pullback Z hZ hp
  let r := ((k*(t-1)-1 : ℕ) : ℝ)
  refine ⟨A.chart.product F, C₀ + (η : ℝ)*(B+A.C) + A.C + (r+1)*A.C +
    r*Real.log 2, ?_⟩
  intro R L U δ X w p₀ hR hδ hX hw hr hg hn
  rw [ProductForm.product_value, mul_ne_zero_iff] at hn
  obtain ⟨P, hP⟩ := A.lift R L U X w hR hX hw hn.1
  have hv'' := hv' P.y (fun he => hn.2 (hF _ _ _ hP he))
  rw [FixedPair.count, A.contacts, sum_empty, zero_add] at hv''
  have hu := P.upper_primitive hd hη hηB (hI X w hr) hv''
  have hl := P.metrics.lower hd
  have hgap := P.detector.first_upper (zero_lt_one.trans_le hR) hw hg
  have hlog := neg_le_neg (Real.log_le_log P.detector.positive hgap)
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hδ.ne'] at hlog
  rw [← cast_count hk ht]
  have hc := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (k*(t-1)-1))
  unfold r
  linarith only [hu, hl, hc]

end BeyondBox.SphereBands
