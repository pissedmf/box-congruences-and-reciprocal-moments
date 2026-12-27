module

public import BeyondBox.LocalAssembly.Prices

/-!
# Every subbox including empty intervals with unrestricted endpoints
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh BeyondBox.SiftTuples BeyondBox.TupleBudgets Real Filter

variable {ι : Type*} [Fintype ι] {Q X q : ℕ} {I J : ι → Segment} {M α : ι → ℝ}
    {D L η ρ R E : ℝ} {s : ℤ} {U : Finset ℕ}

def Rounding (I : ι → Segment) (L R : ℝ) : Prop :=
  ∀ J, Bounded I J → |volume (lower J) (upper J) - realVolume J| ≤
    Fintype.card ι * L ^ (-(R+1)) * (2 ^ Fintype.card ι * realVolume I)

theorem rounding_eventually (α : ι → ℝ) (D R : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ {Q X : ℕ} {I : ι → Segment} {M : ι → ℝ} {s : ℤ} {ρ},
      Setup Q X I M α s D L ρ η → Rounding I L R := by
  filter_upwards [log_small hη (R+1+D) (show (0:ℝ)<1 by norm_num)] with L hL
  intro Q X I M s ρ z J h
  have hl := z.positive
  refine rounding_cost J (by positivity) z.wide.realWidth h.width ?_
  intro i
  have hg := z.h.growth i
  have hh := z.h.long i
  rw [z.hl] at hg hh
  have hm := z.h.positive i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ L ^ (-(R+1))))
  rw [← log_le_log_iff (by norm_num) (by positivity), log_one,
    log_mul (by positivity) (by positivity), log_mul hm.ne' (by positivity),
    log_rpow hl, log_rpow hl]
  linarith [(rpow_le_rpow_of_exponent_le z.one
    (show η ≤ α i by linarith [z.pos,z.rho,z.gaps i])).trans hg]

variable [Nonempty ι]

structure Control (Q : ℕ) (I : ι → Segment) (s : ℤ) (U : Finset ℕ) (E : ℝ) : Prop where
  primes : ∀ p ∈ U, Nat.Prime p
  nn : 0 ≤ E
  bound : ∀ q ∈ Ico Q (2*Q), q.Coprime s.natAbs → ∀ J, Bounded I J →
    ∃ d : SieveInput q s J U, d.cost ≤ E

theorem Setup.control {P : ProductInput} (z : Setup Q X I M α s D L ρ η)
    (h : Estimable P Q I α s L R ρ η) (hr : Rounding I L R)
    (hn : 0 ≤ E) (hc : fee (Fintype.card ι) * realVolume I * L ^ (-R) ≤ E) :
    Control Q I s (logPrimes (L^ρ)) E := by
  refine ⟨fun _ hp => (logPrimes_mem.mp hp).1, hn, ?_⟩
  intro q hq ha J hj
  obtain ⟨d,g⟩ := h q hq ha J hj
  have hv := z.h.volume_pos (by rw [z.hl]; exact z.positive)
  exact ⟨columns d subset_union_right,
    (rounded_bound d subset_union_right g (hr J hj) hv.le).trans hc⟩

namespace Control

variable (d : Control Q I s U E)
include d

theorem atoms (hq : q ∈ Ico Q (2*Q)) (J : Subboxes I) (A : Finset (Valuations ι U)) :
    (∑ y ∈ A, |(∑ t : State Q I, if t.val none = q ∧ inside J.val (sides t.val) ∧
      valuationOf U (sides t.val) = y then ν s t else 0) -
        mainMass s q J.val * observed U s q y|) ≤ E := by
  by_cases hj : Bounded I J.val
  · by_cases ha : q.Coprime s.natAbs
    · obtain ⟨e, he⟩ := d.bound q hq ha J.val hj
      exact (rectangular_atoms (w := modelTuple s) e.includes (ambient_cover hq J)
        d.primes e.localInput A _).trans (e.atomCost_le.trans he)
    · refine le_trans (le_of_eq (sum_eq_zero fun y _ => ?_)) d.nn
      rw [mainMass, series, ite_eq_right ha, mul_zero, zero_mul, sub_zero, abs_eq_zero]
      apply sum_eq_zero
      intro t _
      split
      next h =>
        change modelOnBox (t.val none) s (sides t.val) = 0
        rw [h.1]
        exact model_inadmissible ha _
      next => rfl
  · obtain ⟨hv,he⟩ := unbounded_empty J hj
    simpa only [he, false_and, and_false, ↓reduceIte, sum_const_zero, mainMass, hv,
      zero_mul, sub_zero, abs_zero] using d.nn

theorem mass (hq : q ∈ Ico Q (2*Q)) (J : Subboxes I) :
    |(∑ t : State Q I, if t.val none = q ∧ inside J.val (sides t.val) then ν s t else 0) -
      mainMass s q J.val| ≤ E := by
  by_cases hj : Bounded I J.val
  · by_cases ha : q.Coprime s.natAbs
    · obtain ⟨e, he⟩ := d.bound q hq ha J.val hj
      exact (rectangular_mass (w := modelTuple s) (ambient_cover hq J)
        e.localInput _).trans ((add_le_add (e.localInput.massCost_le _) le_rfl).trans
          (e.atomCost_le.trans he))
    · unfold ν
      rw [sum_at_modulus (ambient_cover hq J)]
      have hz (x : ι → ℕ) : modelTuple s (place q x) = 0 := model_inadmissible ha x
      simpa only [mainMass, series, ite_eq_right ha, mul_zero, hz, sum_const_zero,
        sub_zero, abs_zero] using d.nn
  · obtain ⟨hv,he⟩ := unbounded_empty J hj
    simpa only [he, and_false, ↓reduceIte, sum_const_zero, mainMass, hv,
      zero_mul, sub_zero, abs_zero] using d.nn

theorem total :
    |(∑ t : State Q I, ν s t) - realVolume I * sigmaQ (Fintype.card ι) s.natAbs Q| ≤ Q * E := by
  have h (q) (hq : q ∈ Ico Q (2*Q)) :
      |(∑ x ∈ grid I, modelTuple s (place q x)) - mainMass s q I| ≤ E := by
    let J : Subboxes I := ⟨I, fun _ => Set.Subset.rfl⟩
    have ht := d.mass hq J
    unfold ν at ht
    rwa [sum_at_modulus (ambient_cover hq J)] at ht
  unfold ν sigmaQ
  rw [ambient_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2 * Q - Q = Q by omega]

end Control

end BeyondBox.LocalAssembly
