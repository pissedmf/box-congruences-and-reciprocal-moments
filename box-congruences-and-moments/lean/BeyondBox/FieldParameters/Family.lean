module

public import BeyondBox.FieldParameters.Partition
public import BeyondBox.FieldParameters.Digits

/-!
# Local moments, monotone rows and their bounds from the local domains
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open MeasureTheory Filter

structure Family (X : Type*) {Y : Nat.Primes → Type*} [∀ p, MeasurableSpace (Y p)]
    (μ : ∀ p, Measure (Y p)) (m B b : ℕ) where
  C : ℝ
  nonneg : 0 ≤ C
  place : ∀ p, Place X (μ p) p m B b C

namespace Family

variable {X : Type*} {Y : Nat.Primes → Type*} [∀ p, MeasurableSpace (Y p)]
    {μ : ∀ p, Measure (Y p)} {m B b : ℕ} (U : Family X μ m B b)

def rows : Local X where
  rows := fun p ↦ (U.place p).cells.cell
  wt := fun p ↦ (U.place p).cells.wt (μ p)
  K := fun p n x ↦ p.val ^ (U.place p).depth n x
  R := fun p ↦ (U.place p).weight
  nonneg := fun _ _ _ _ ↦ measureReal_nonneg
  pos := fun p n x _ ↦ ⟨pow_pos p.property.pos _, (U.place p).positive n x⟩
  prime := by
    intro p n x _ hn
    exact dvd_pow_self p.val (fun he ↦ hn (by rw [he, pow_zero]))

def loss (hb : 0 < b) : ℝ := ∏ p ∈ (Modulus.ofNat b hb).U, (U.place p).high

theorem ordinary (hb : 0 < b) : U.rows.Ordinary (2 * (m:ℝ) / B) := by
  have hfin := (Modulus.ofNat b hb).U.finite_toSet
  filter_upwards [hfin.compl_mem_cofinite] with p hp
  have h : ¬p.val ∣ b := fun he ↦ hp (((Modulus.ofNat b hb).support p).mpr he)
  obtain ⟨hl, hh⟩ := (U.place p).good h
  intro n x _
  simpa only [rows, hl, hh, one_mul] using (U.place p).weight_bounds n x

def bounds (hb : 0 < b) (G : Region (2 * (m:ℝ) / B)) (hg : U.loss hb ≤ G.C) :
    Local.Bounds U.rows b G where
  c := fun p ↦ (U.place p).high
  one := fun p ↦ (U.place p).high_one
  total := by
    intro S
    let s := (Modulus.ofNat b hb).U
    refine le_trans ?_ hg
    have he : ∏ p ∈ S ∩ s, (U.place p).high = ∏ p ∈ S, (U.place p).high := by
      refine prod_subset inter_subset_left fun p hp hn ↦ ?_
      exact ((U.place p).good (fun hd ↦ hn
        (mem_inter.mpr ⟨hp, ((Modulus.ofNat b hb).support p).mpr hd⟩))).2
    rw [← he]
    exact prod_le_prod_of_subset_of_one_le₀ inter_subset_right
      (fun p _ ↦ zero_le_one.trans (U.place p).high_one) (fun p _ _ ↦ (U.place p).high_one)
  trivial := by
    intro p n x _ hp hk
    obtain ⟨hl, hh⟩ := (U.place p).good hp
    have h := (U.place p).weight_bounds n x
    change p.val ^ (U.place p).depth n x = 1 at hk
    rw [hl, hh, hk, Nat.cast_one, Real.one_rpow, one_mul] at h
    exact le_antisymm h.2 h.1
  bound := fun p n x _ ↦ ((U.place p).weight_bounds n x).2

variable [∀ p, IsFiniteMeasure (μ p)]

def depths : DepthRows U.rows where
  C := U.C
  nonneg := U.nonneg
  total := fun p n ↦ ((U.place p).cells.total (μ p) n).trans (U.place p).total
  depth := fun p ↦ (U.place p).depth
  excess := fun _ _ _ _ ↦ rfl
  cap := fun _ _ _ _ ↦ min_le_left _ _
  mass := by
    intro p n i
    let A := U.place p
    change (∑ x ∈ A.cells.cell n with A.depth n x = i+1, A.cells.wt (μ p) n x) ≤ _
    rw [A.cells.filtered]
    refine le_trans (measureReal_mono ?_) (A.tail i)
    intro y hy
    change A.depth n (A.cells.read n y) = i+1 at hy
    rw [A.read_depth] at hy
    exact hy ▸ min_le_right n (A.k y)

def refinement : Refinement U.rows where
  parent := fun p ↦ (U.place p).cells.forget
  maps := fun p ↦ (U.place p).cells.parent
  push := fun p n x _ ↦ (U.place p).cells.split_weight (μ p) n x
  increase := by
    intro p n x hx
    obtain ⟨hk, hw⟩ := (U.place p).increasing n x hx
    exact ⟨pow_le_pow_right₀ p.property.pos hk, hw⟩

def realization (p : Nat.Primes) :
    Realization U.refinement p (μ p)
      (fun y ↦ localWeight B p ((U.place p).v y) ((U.place p).d y)) where
  read := (U.place p).cells.read
  mem := (U.place p).cells.mem
  coherent := (U.place p).cells.coherent
  measurable := (U.place p).cells.measured
  mass := fun _ _ _ ↦ rfl
  stabilizes := by
    refine ae_of_all _ fun y ↦ ?_
    filter_upwards [eventually_gt_atTop ((U.place p).k y)] with n hn
    exact ((U.place p).read_weight n y).trans (ite_eq_left hn)

end Family

end BeyondBox.FieldParameters
