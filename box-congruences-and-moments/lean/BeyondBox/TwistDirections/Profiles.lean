module

public import BeyondBox.TwistDirections.Constant
public import BeyondBox.TwistDirections.Simplex

/-!
# Logarithmic truncations and their boundary costs
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter
open scoped Classical

namespace BeyondBox.TwistDirections

open scoped Topology
open BeyondBox.TwistAsymptotic

/-- The mass laws for the exact weight and its positive majorant. -/
structure Profiles (n : ℕ) (P : Type*) where
  good : P → Fin n → ℕ
  bad : P → ℕ
  pos : ∀ p i, 0 < good p i
  badpos : ∀ p, 0 < bad p
  a : P → ℝ
  b : P → ℝ
  ca : ℝ
  cb : ℝ
  main : Weight good bad a ca
  major : Weight good bad b cb
  select : Finset (Fin n) → ℝ → ℝ → ℝ → ℝ → Finset P
  mem : ∀ J L c δ X, 1 < X → ∀ p, p ∈ select J L c δ X ↔
    exponents good X p ∈ region J L c ∧ (bad p:ℝ) ≤ X^δ

namespace Profiles

variable {P : Type*} {n : ℕ} (T : Profiles n P) (J : Finset (Fin n)) (L η X : ℝ)

def m := modulus T.good T.bad

theorem mpos (p : P) : 0 < T.m p :=
  mul_pos (T.badpos p) (prod_pos fun i _ => T.pos p i)

/-- The four truncations are the interior polytope, its supporting simplex,
the enlarged polytope, and the enlarged simplex with a loose bad-part cutoff. -/
def core := T.select J (L-2*η) (1/4-η) (η/20) X
def baseSet := T.select ∅ (L-2*η) (1/4-η) (η/20) X
def hood := T.select J (L+η) (1/4+η) (η/20) X
def full := T.select ∅ (L+η) (1/4+η) 2 X

def prefactor := ∑ p ∈ T.core J L η X, T.a p

def boundary :=
  3*η * (∑ p ∈ T.full L η X, T.b p) +
  (∑ p ∈ T.full L η X \ T.baseSet L η X, T.b p) +
  (∑ p ∈ T.hood J L η X \ T.core J L η X, T.b p)

variable {L η X}

theorem core_base (hX : 1 < X) : T.core J L η X ⊆ T.baseSet L η X := by
  intro p hp
  obtain ⟨⟨h,_⟩,hb⟩ := (T.mem _ _ _ _ X hX p).mp hp
  exact (T.mem _ _ _ _ X hX p).mpr ⟨⟨h,by simp⟩, hb⟩

theorem core_hood (hη : 0 < η) (hX : 1 < X) :
    T.core J L η X ⊆ T.hood J L η X := by
  intro p hp
  obtain ⟨h,hb⟩ := (T.mem _ _ _ _ X hX p).mp hp
  exact (T.mem _ _ _ _ X hX p).mpr ⟨inner_subset_outer J hη.le h, hb⟩

theorem base_full (hη : 0 < η) (hη' : η < 1) (hX : 1 < X) :
    T.baseSet L η X ⊆ T.full L η X := by
  intro p hp
  obtain ⟨⟨⟨h,ht⟩,_⟩,hb⟩ := (T.mem _ _ _ _ X hX p).mp hp
  exact (T.mem _ _ _ _ X hX p).mpr ⟨⟨⟨h,by linarith⟩,by simp⟩,
    hb.trans (Real.rpow_le_rpow_of_exponent_le hX.le (by linarith))⟩

theorem hood_full (hη' : η < 1) (hX : 1 < X) :
    T.hood J L η X ⊆ T.full L η X := by
  intro p hp
  obtain ⟨⟨h,_⟩,hb⟩ := (T.mem _ _ _ _ X hX p).mp hp
  exact (T.mem _ _ _ _ X hX p).mpr ⟨⟨h,by simp⟩,
    hb.trans (Real.rpow_le_rpow_of_exponent_le hX.le (by linarith))⟩

variable [Countable P]

theorem select_limit {w : P → ℝ} {C c δ : ℝ} (F : Weight T.good T.bad w C)
    (hδ : 0 < δ) :
    Tendsto (fun X => (∑ p ∈ T.select J L c δ X, w p) / Real.log X ^ n) atTop
      (𝓝 (C * volume.real (region J L c))) := by
  apply F.finite_limit hδ isCompact_region (fun _ h => h.1.1) volume_frontier_region
    (L := L) (fun _ h => h.1.2)
  exact (eventually_gt_atTop (1:ℝ)).mono fun X hX => T.mem _ _ _ _ X hX

theorem main_limit (hη : 0 < η) :
    Tendsto (fun X => T.prefactor J L η X / Real.log X ^ n) atTop
      (𝓝 (T.ca * volume.real (inner J L η))) :=
  T.select_limit J T.main (show 0 < η/20 by positivity)

def boundaryVolume (J : Finset (Fin n)) (L C η : ℝ) :=
  3*η * (C * volume.real (outer (∅ : Finset (Fin n)) L η)) +
  (C * volume.real (outer (∅ : Finset (Fin n)) L η) -
    C * volume.real (inner (∅ : Finset (Fin n)) L η)) +
  (C * volume.real (outer J L η) - C * volume.real (inner J L η))

theorem boundary_limit (hη : 0 < η) (hη' : η < 1) :
    Tendsto (fun X => T.boundary J L η X / Real.log X ^ n) atTop
      (𝓝 (boundaryVolume J L T.cb η)) := by
  have hδ : 0 < η/20 := by positivity
  have hF := T.select_limit ∅ (L := L+η) (c := 1/4+η) T.major (show (0:ℝ) < 2 by norm_num)
  have hB := T.select_limit ∅ (L := L-2*η) (c := 1/4-η) T.major hδ
  have hO := T.select_limit J (L := L+η) (c := 1/4+η) T.major hδ
  have hI := T.select_limit J (L := L-2*η) (c := 1/4-η) T.major hδ
  refine (((hF.const_mul (3*η)).add (hF.sub hB)).add (hO.sub hI)).congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
  rw [boundary, sum_sdiff_eq_sub (T.base_full hη hη' hX),
    sum_sdiff_eq_sub (T.core_hood J hη hX)]
  unfold full baseSet hood core
  ring

theorem boundary_vanishes (J : Finset (Fin (n+1))) (C : ℝ) (hL : 0 < L) (hl : L ≤ 1/2) :
    Tendsto (boundaryVolume J L C) (𝓝[>] 0) (𝓝 0) := by
  have hF := (outer_vol_limit (∅ : Finset (Fin (n+1))) hL hl).const_mul C
  have hB := (inner_vol_limit (∅ : Finset (Fin (n+1))) hL hl).const_mul C
  have hO := (outer_vol_limit J hL hl).const_mul C
  have hI := (inner_vol_limit J hL hl).const_mul C
  have h0 : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (((h0.const_mul 3).mul hF).add (hF.sub hB)).add (hO.sub hI)
  rw [mul_zero,zero_mul,sub_self,sub_self,zero_add,zero_add] at ht
  exact ht

end Profiles

end BeyondBox.TwistDirections
