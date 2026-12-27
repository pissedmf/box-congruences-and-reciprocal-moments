module

public import BeyondBox.SquareAlgebra.Powers

/-!
# A strict logarithmic slope forces a fixed exceptional equation
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Icosahedron Filter Real MvPolynomial

variable {s : ℕ} {ok : ℝ → Triple → Prop} {κ C : ℝ}

private theorem chart_exception (hC : 0 < C) (hR : BranchSize ok) (hs : 0 < s)
    (hsl : 10 < (2-κ) * s) (b : Fin s → Slot s) {I : Ideal (Equations s)} (hi : I.IsPrime)
    (hd : DenseProjection b I) (ho : ∀ i, branchAt i ∉ I) (m : Chart ok I)
    (ht : Truncated m) :
    ∃ Q ∉ I, ∀ᶠ H : ℝ in atTop, ∀ t, Powers s ok κ C H t →
      I ≤ RingHom.ker (eval t) → eval t Q = 0 := by
  let : Field m.K := m.instField
  let : CharZero m.K := m.instCharZero
  have hg (i : Fin s) : F (m.z (i,false)) (m.z (i,true)) ≠ 0 := by
    rw [← aeval_branchAt]
    exact mt (m.generic _).mp (ho i)
  obtain ⟨e, he, a, ha, hw, hs'⟩ := selected_log_forms m.z b I hd m.generic hg
  obtain ⟨P, hP, c, hc⟩ := m.exterior e a ha hw hs'
  obtain ⟨N, hN, hε⟩ := small_error m.B
  obtain ⟨Q, hQ, d, hv⟩ := ht N hN
  let B := log 7200 + s * log C + 2 * m.B + (N : ℝ)⁻¹ * m.B + c + d + 2 * (e : ℝ) * m.B
  refine ⟨m.comparison * (P * Q), hi.mul_notMem m.dense (hi.mul_notMem hP hQ), ?_⟩
  filter_upwards [m.compare, slope_contradiction hsl he B, eventually_gt_atTop (1 : ℝ)]
    with H hcomp hbad hH t hx hI
  obtain ⟨x, n, q, hx, rfl⟩ := hx
  by_contra h
  rw [map_mul, map_mul] at h
  have h := (show _ ∧ _ ∧ _ from ⟨(mul_ne_zero_iff.mp h).1, mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2⟩)
  obtain ⟨hcoord, hpole, hamp, T, hT, hcount⟩ := hcomp x hx.points hI h.1
  have hsum : (e : ℝ) * (log H - m.B) ≤ ∑ j, m.coordinate (point x) (a j).1 := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun j _ => hcoord (a j).1))
  have hlog := hx.count hs hR (zero_lt_one.trans hH) hC T hT
  have hwedge := hc _ hI h.2.1
  have hvoj := hv _ hI h.2.2
  have herror := mul_le_mul_of_nonneg_left hamp (show 0 ≤ (N : ℝ)⁻¹ by positivity)
  have hsmall := mul_le_mul_of_nonneg_right hε (log_nonneg hH.le)
  unfold B at hbad
  linarith only [hbad, hsum, hpole, hcount, hlog, hwedge, hvoj, herror, hsmall]

theorem projection_exclusion (hC : 0 < C) (hd : ∀ H x, ok H x → 0 < x.1) (hR : BranchSize ok)
    (hm : Models ok κ C) (hs : 0 < s) (hsl : 10 < (2-κ) * s) (b : Fin s → Slot s) :
    AvoidsGeneric b (Powers s ok κ C) := by
  intro I hi hdom
  by_cases ho : ∀ i, branchAt i ∉ I
  · rcases hm s hs hsl I hi ho with ⟨Q, hQ, he⟩ | ⟨m, ht⟩
    · exact ⟨Q, hQ, Eventually.of_forall fun _ t _ => he t⟩
    · exact chart_exception hC hR hs hsl b hi hdom ho m ht
  · push Not at ho
    obtain ⟨i, hi'⟩ := ho
    refine ⟨1, hi.one_notMem, Eventually.of_forall fun H t hx hI => ?_⟩
    obtain ⟨x, n, q, hx, rfl⟩ := hx
    exact (hx.off_branch hd hR i (hI hi')).elim

theorem power_exclusion (hC : 0 < C) (hd : ∀ H x, ok H x → 0 < x.1) (hR : BranchSize ok)
    (hm : Models ok κ C) (hs : 0 < s) (hsl : 10 < (2-κ) * s) (b : Bool) :
    AvoidsGeneric (along b) (Powers s ok κ C) :=
  projection_exclusion hC hd hR hm hs hsl (along b)

end BeyondBox.SquareAlgebra
