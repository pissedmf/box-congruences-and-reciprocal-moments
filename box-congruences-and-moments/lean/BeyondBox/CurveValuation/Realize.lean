module

public import BeyondBox.CurveValuation.Plan

/-!
# Valuation identities for each disc in the finite schedule
-/

@[expose] public section

noncomputable section

open Filter Polynomial Finset BeyondBox.Size BeyondBox.Discs
open scoped Classical Topology

namespace BeyondBox.CurveValuation

open Stage Gauge

variable {ι : Type} {U : Stream ι} {T : Tape U} {K : Subfield U.Limit}

namespace Plan

variable (A : Plan T K)

def difference (x : K) (s : Stage ι K) (P : Poly (T.v s.2)) :=
  (P.v (T.read s.2 (A.p x false)) - T.base s.2 (A.p x false) -
    (P.v (T.read s.2 (A.p x true)) - T.base s.2 (A.p x true))) / rho s

def departure (s : Stage ι K) (P : Poly (T.v s.2)) (y : K) (b : Bool) :=
  |(P.v (T.read s.2 (A.p y b)) - T.base s.2 (A.p y b)) / rho s|

theorem signed (x : K) (s : Stage ι K) (P : Poly (T.v s.2)) {z : ℝ}
    (h : z * (rho s / T.length s.2) = ∑ j, (A.marking x s).a j *
      (P.v ((A.marking x s).p j) - ((T.v s.2).gauss 0).v ((A.marking x s).p j))) :
    z = A.difference x s P := by
  change z * _ = ∑ j : Index s, _ at h
  rw [Fintype.sum_sum_type] at h
  have hz : (∑ j : ↥(active s) × Bool, (A.marking x s).a (.inr j) *
      (P.v ((A.marking x s).p (.inr j)) -
        ((T.v s.2).gauss 0).v ((A.marking x s).p (.inr j)))) = 0 := by
    exact sum_eq_zero fun ⟨_,_⟩ _ => zero_mul _
  rw [hz,add_zero,Fintype.sum_bool] at h
  apply mul_right_cancel₀ (div_pos (Stage.pos s) (T.pos s.2)).ne'
  rw [h]
  simp only [marking,Bool.false_eq_true,↓reduceIte,difference,Tape.base]
  have := (Stage.pos s).ne'
  field_simp
  ring

theorem charge (x : K) (s : Stage ι K) (P : Poly (T.v s.2)) {z : ℝ}
    (h : ∀ j, (A.marking x s).w j *
      |P.v ((A.marking x s).p j) - ((T.v s.2).gauss 0).v ((A.marking x s).p j)| ≤
        z * (rho s / T.length s.2)) :
    ∀ y ∈ active s, ∀ b, A.departure s P y b ≤ z / A.fee y := by
  intro y hy b
  have ht := h (.inr (⟨y,hy⟩,b))
  change A.fee y / T.length s.2 *
    |P.v (T.read s.2 (A.p y b)) - T.base s.2 (A.p y b)| ≤ _ at ht
  have hm := T.pos s.2
  have hr := Stage.pos s
  have hf := A.pos y
  rw [departure,abs_div,abs_of_pos hr]
  field_simp at ht ⊢
  linarith

theorem realize (x : K) (s : Stage ι K) :
    ∃ M : Marks, (∑ i, M.w i) = 2 + ∑ j, ((A.marking x s).p j).natDegree *
        (2 * (A.marking x s).w j) ∧
      M.value = A.difference x s ((primary T K).atIndex s) ∧
      ∀ d : M.Disc, ∃ P : Poly (T.v s.2),
        |slope T s P| ≤ d.cost ∧ max 0 (-(slope T s P)) = d.loss ∧
        d.change = A.difference x s P ∧
        ∀ y ∈ active s, ∀ b, A.departure s P y b ≤ d.cost / A.fee y := by
  have hr := Stage.pos s
  have hm := T.pos s.2
  have h := div_pos hr hm
  obtain ⟨M,hmass,hv,hd⟩ := (A.marking x s).realize (T.v s.2) h
  refine ⟨M,hmass,A.signed x s _ hv,fun d => ?_⟩
  obtain ⟨P,hx,hl,hw,hg⟩ := hd d
  refine ⟨P,?_,?_,A.signed x s P hg,A.charge x s P hw⟩
  · rw [slope,abs_div,abs_mul,abs_of_pos hr,abs_of_pos hm]
    field_simp at hx ⊢
    linarith
  rw [slope,← neg_div,← neg_mul]
  have he : max 0 (-(P.v X) * T.length s.2 / rho s) =
      max 0 (-P.v X) * T.length s.2 / rho s := by
    rw [max_mul_of_nonneg _ _ hm.le,zero_mul,← max_div_div_right hr.le,zero_div]
  rw [he,hl]
  field_simp

end Plan

end BeyondBox.CurveValuation
