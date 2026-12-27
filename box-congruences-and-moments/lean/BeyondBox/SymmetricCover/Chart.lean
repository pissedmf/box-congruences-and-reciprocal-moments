module

public import BeyondBox.SymmetricCover.PadicLaw
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Normalized Haar measure in the affine slope chart
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Measure
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {R : Type*} [CommRing R] {p : R} {s t : Set R}

def unitSet (p : R) := {x : R | ¬p ∣ x}

def onSlope (p : R) (s : Set R) :=
  {z : R × R | ¬p ∣ z.2 ∧ ∃ x ∈ s, z.1 = x * z.2}

theorem unitSet_eq (p : R) : unitSet p = (ball p 0 1)ᶜ := by
  ext x
  simp [unitSet, ball]

theorem slope_union (p : R) (s t : Set R) : onSlope p (s ∪ t) = onSlope p s ∪ onSlope p t := by
  ext z
  constructor
  · rintro ⟨hv, x, hx | hx, he⟩
    · exact Or.inl ⟨hv, x, hx, he⟩
    · exact Or.inr ⟨hv, x, hx, he⟩
  · rintro (⟨hv, x, hx, he⟩ | ⟨hv, x, hx, he⟩)
    · exact ⟨hv, x, Or.inl hx, he⟩
    · exact ⟨hv, x, Or.inr hx, he⟩

theorem slope_mem [IsDomain R] {v : R} (hv : ¬p ∣ v) (x : R) :
    (x * v, v) ∈ onSlope p s ↔ x ∈ s := by
  constructor
  · rintro ⟨-, y, hy, he⟩
    have hn : v ≠ 0 := fun e => hv (by rw [e]; exact dvd_zero _)
    exact (mul_right_cancel₀ hn he).symm ▸ hy
  · exact fun h => ⟨hv, x, h, rfl⟩

theorem slope_diff [IsDomain R] (p : R) (s t : Set R) :
    onSlope p (s \ t) = onSlope p s \ onSlope p t := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨hv, x, ⟨hs, ht⟩, he⟩
    change u = x * v at he
    subst u
    exact ⟨(slope_mem hv x).mpr hs, fun e => ht ((slope_mem hv x).mp e)⟩
  · rintro ⟨⟨hv, x, hs, he⟩, ht⟩
    exact ⟨hv, x, ⟨hs, fun h => ht ⟨hv, x, h, he⟩⟩, he⟩

theorem slope_disjoint [IsDomain R] (hd : Disjoint s t) :
    Disjoint (onSlope p s) (onSlope p t) := by
  refine Set.disjoint_left.mpr ?_
  rintro ⟨u, v⟩ ⟨hv, x, hs, he⟩ ht
  change u = x * v at he
  subst u
  exact Set.disjoint_left.mp hd hs ((slope_mem hv x).mp ht)

variable {q : ℕ} [Fact q.Prime]

theorem slope_ball (x : ℤ_[q]) (n : ℕ) :
    onSlope (q : ℤ_[q]) (ball (q : ℤ_[q]) x n) =
      Prod.snd ⁻¹' unitSet (q : ℤ_[q]) ∩
      (fun z : ℤ_[q] × ℤ_[q] => z.1 - x * z.2) ⁻¹' ball (q : ℤ_[q]) 0 n := by
  ext ⟨u, v⟩
  change (¬(q : ℤ_[q]) ∣ v ∧ ∃ y ∈ ball (q : ℤ_[q]) x n, u = y * v) ↔
    ¬(q : ℤ_[q]) ∣ v ∧ (q : ℤ_[q]) ^ n ∣ u - x * v - 0
  rw [sub_zero]
  apply and_congr_right
  intro hv
  obtain ⟨y, he⟩ := ((padic_local v hv).dvd : v ∣ u)
  rw [he, mul_comm v y, ← sub_mul, prime_pow_cancel PadicInt.prime_p hv]
  constructor
  · intro h
    exact (slope_mem (s := ball (q : ℤ_[q]) x n) hv y).mp ⟨hv, h⟩
  · exact fun h => ⟨y, h, rfl⟩

variable [MeasurableSpace ℤ_[q]] [BorelSpace ℤ_[q]]

theorem unitSet_measurable : MeasurableSet (unitSet (q : ℤ_[q])) := by
  rw [unitSet_eq]
  exact (padic_ball_measurable _ _).compl

theorem Cylinder.slope_measurable {s : Set ℤ_[q]} (hs : Cylinder (q : ℤ_[q]) s) :
    MeasurableSet (onSlope (q : ℤ_[q]) s) := by
  induction hs with
  | residue x n =>
    rw [slope_ball]
    exact (unitSet_measurable.preimage measurable_snd).inter
      ((padic_ball_measurable _ _).preimage (by fun_prop))
  | union _ _ ih₁ ih₂ => rw [slope_union]; exact ih₁.union ih₂
  | diff _ _ ih₁ ih₂ => rw [slope_diff]; exact ih₁.diff ih₂

variable (μ : Measure ℤ_[q]) [IsProbabilityMeasure μ] [IsAddRightInvariant μ]

theorem unit_mass : μ.real (unitSet (q : ℤ_[q])) = 1 - (q : ℝ)⁻¹ := by
  rw [unitSet_eq, probReal_compl_eq_one_sub (padic_ball_measurable _ _),
    padic_residue_mass, pow_one]

theorem slope_ball_mass (x : ℤ_[q]) (n : ℕ) :
    (μ.prod μ).real (onSlope (q : ℤ_[q]) (ball (q : ℤ_[q]) x n)) =
      (1 - (q : ℝ)⁻¹) * (q : ℝ)⁻¹ ^ n := by
  have he (v : ℤ_[q]) :
      μ ((fun u => (u, v)) ⁻¹' onSlope (q : ℤ_[q]) (ball (q : ℤ_[q]) x n)) =
        (unitSet (q : ℤ_[q])).indicator (fun _ => μ (ball (q : ℤ_[q]) 0 n)) v := by
    by_cases hv : (q : ℤ_[q]) ∣ v
    · rw [Set.indicator_of_notMem (show v ∉ unitSet (q : ℤ_[q]) from fun h => h hv)]
      simp [onSlope, hv]
    · rw [Set.indicator_of_mem (show v ∈ unitSet (q : ℤ_[q]) from hv)]
      have hv' : (fun u => (u, v)) ⁻¹' onSlope (q : ℤ_[q]) (ball (q : ℤ_[q]) x n) = ball (q : ℤ_[q]) (x * v) n := by
        rw [slope_ball]
        ext u
        simp [ball, unitSet, hv]
      rw [hv', ← measureReal_eq_measureReal_iff, padic_residue_mass, padic_residue_mass]
  have hm : MeasurableSet (onSlope (q : ℤ_[q]) (ball (q : ℤ_[q]) x n)) :=
    (Cylinder.residue x n).slope_measurable
  rw [measureReal_def, prod_apply_symm hm]
  simp_rw [he]
  rw [lintegral_indicator unitSet_measurable, setLIntegral_const, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, padic_residue_mass, unit_mass, mul_comm]

def slopeLaw : BallLaw (q : ℤ_[q]) q where
  mass := fun s => (μ.prod μ).real (onSlope (q : ℤ_[q]) s) / (1 - (q : ℝ)⁻¹)
  residue := by
    intro x n
    have h : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
    rw [slope_ball_mass, mul_div_cancel_left₀ _ (sub_pos.mpr (inv_lt_one_of_one_lt₀ h)).ne']
  additive := by
    intro s t _ ht hd
    rw [slope_union, measureReal_union (slope_disjoint hd) ht.slope_measurable, add_div]

theorem slope_mass (s : Set ℤ_[q]) :
    (μ.prod μ).real (onSlope (q : ℤ_[q]) s) = (1 - (q : ℝ)⁻¹) * (slopeLaw μ).mass s := by
  have h : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  exact (mul_div_cancel₀ _ (sub_pos.mpr (inv_lt_one_of_one_lt₀ h)).ne').symm

end BeyondBox.SymmetricCover
