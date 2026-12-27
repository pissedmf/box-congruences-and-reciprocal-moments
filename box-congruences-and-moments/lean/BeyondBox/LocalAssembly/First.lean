module

public import BeyondBox.LocalAssembly.Control

/-!
# Combining the single-search miss estimate with the arithmetic singular series
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh BeyondBox.SiftTuples BeyondBox.TupleBudgets Real Filter
open BeyondBox.MarkedThreshold BeyondBox.MarkedComparison

variable {ι : Type*} {Q X q K : ℕ} {I : ι → Segment} {M α : ι → ℝ}
  {D L η ρ R : ℝ} {s : ℤ}

def charge (k : ℕ) : ℝ := (1 + (k:ℝ)) * 2^k

theorem charge_pos (k : ℕ) : 0 < charge k := by unfold charge; positivity

theorem single_arithmetic {B T V S A C : ℝ} {k : ℕ}
    (h : |A - C * S * B| ≤ 2^k * V * (1+S) * B * T)
    (hr : |C-V| ≤ k * T * (2^k * V))
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hV : 0 ≤ V) (hS : 0 ≤ S) :
    |A - B * (V*S)| ≤ charge k * V * (1+S) * B * T := by
  refine (abs_sub_le A (C * S * B) _).trans ((add_le_add h (show _ ≤ k*T*(2^k*V)*S*B from ?_)).trans ?_)
  · rw [mul_comm B, ← sub_mul, ← sub_mul, abs_mul, abs_mul,
      abs_of_nonneg hS, abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hS) hB
  · unfold charge
    linarith [show 0 ≤ (k:ℝ)*T*(2^k*V)*B by positivity]

def misses (B : Layout ι) (K : ℕ) (x : ι → ℕ) : Prop :=
  ∀ i r, ((primary B i r).filter fun j => ¬emptyBand band j (x i)).card < K

variable [Fintype ι] [Nonempty ι] {P : ProductInput}

namespace Setup

variable (z : Setup Q X I M α s D L ρ η)
include z

omit [Nonempty ι] in
theorem volume_pos : 0 < realVolume I := z.h.volume_pos (by rw [z.hl]; exact z.positive)

theorem first_sum (K : ℕ) :
    (∑ t ∈ firstMiss Q I (layout X L ρ η α) K, ν s t) =
      ∑ q ∈ Ico Q (2*Q), ∑ x ∈ grid I, if misses (layout X L ρ η α) K x then
        modelTuple s (place q x) else 0 := by
  have he : firstMiss Q I (layout X L ρ η α) K =
      univ.filter fun t : State Q I => misses (layout X L ρ η α) K (sides t.val) := by
    ext t
    rw [first_iff _ z.e.positive z.high t, mem_filter, and_iff_right (mem_univ _)]
    rfl
  rw [he, sum_filter]
  exact ambient_sum I (fun x =>
    if misses (layout X L ρ η α) K (sides x) then modelTuple s x else 0)

variable (g : WeightScale s (Fintype.card ι) L R η)
    (h : Estimable P Q I α s L R ρ η) (hr : Rounding I L R)
    (hK : 0 < K) (hR : (Fintype.card ι:ℝ) + η/3 ≤ R)
include g h hr hK hR

theorem first_point (hq : q ∈ Ico Q (2*Q)) :
    |(∑ x ∈ grid I, if misses (layout X L ρ η α) K x then modelTuple s (place q x) else 0) -
      primaryRate K α ρ η L * mainMass s q I| ≤
    charge (Fintype.card ι) * realVolume I * (1 + series (Fintype.card ι) s.natAbs q) *
      primaryRate K α ρ η L * L ^ (-(η/3)) := by
  have hb : 0 ≤ primaryRate K α ρ η L := (failureRate_mem _ _).1
  have hs := series_positive (Fintype.card ι) s.natAbs q
  have hv := z.volume_pos
  have hl := z.positive
  by_cases hc : q.Coprime s.natAbs
  · obtain ⟨d, hd⟩ := h q hq hc I (bounded_self I)
    have ht := hd.primary hK hR (primary (layout X L ρ η α)) (primary_disjoint _)
      (fun i j hj => (z.primary_range g i j hj).1)
      (fun i j hj => (z.primary_range g i j hj).2.1)
      (fun i j hj => (z.primary_range g i j hj).2.2)
    rw [height_product, z.fair, ← series_eq d.modulus z.e.hs] at ht
    rw [sum_filter] at ht
    rw [mainMass]
    refine single_arithmetic (C := volume (lower I) (upper I)) ?_ ?_ hb (by positivity) hv.le hs
    · refine le_trans (le_of_eq ?_) ht
      congr 2
      refine sum_congr rfl fun x _ => ?_
      unfold misses
      split_ifs <;> rfl
    have he : L ^ (-(R+1)) ≤ L ^ (-(η/3)) :=
      rpow_le_rpow_of_exponent_le z.one (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)])
    exact (hr I (bounded_self I)).trans (by gcongr)
  · have hz (x : ι → ℕ) : modelTuple s (place q x) = 0 := model_inadmissible hc x
    have hh := charge_pos (Fintype.card ι)
    apply le_trans (b := 0)
    · simp only [mainMass, series, ite_eq_right hc, mul_zero, hz, ite_self, sum_const_zero,
        sub_zero, abs_zero, le_refl]
    · positivity

theorem first_bound :
    |(∑ t ∈ firstMiss Q I (layout X L ρ η α) K, ν s t) -
      primaryRate K α ρ η L * (realVolume I * sigmaQ (Fintype.card ι) s.natAbs Q)| ≤
    (charge (Fintype.card ι) * (1 + blockConstant (Fintype.card ι) s.natAbs)) *
      (Q * realVolume I * primaryRate K α ρ η L) * L ^ (-(η/3)) := by
  rw [z.first_sum, sigmaQ, mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q hq =>
    z.first_point g h hr hK hR hq).trans ?_)
  simp only [← sum_mul, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
    Nat.card_Ico, show 2*Q-Q = Q by omega]
  have hh := charge_pos (Fintype.card ι)
  have hb : 0 ≤ primaryRate K α ρ η L := (failureRate_mem _ _).1
  have hl := z.positive
  have hw := block_upper (Fintype.card ι) s.natAbs z.h.modulus z.volume_pos.le
  unfold sigmaQ at hw
  exact le_trans (le_of_eq (by ring : _ =
    charge (Fintype.card ι) *
    ((Q:ℝ) * realVolume I + realVolume I * ∑ q ∈ Ico Q (2*Q), series (Fintype.card ι) s.natAbs q) *
      primaryRate K α ρ η L * L^(-(η/3))))
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) hh.le) hb) (by positivity)).trans_eq
      (by ring))

end Setup

end BeyondBox.LocalAssembly
