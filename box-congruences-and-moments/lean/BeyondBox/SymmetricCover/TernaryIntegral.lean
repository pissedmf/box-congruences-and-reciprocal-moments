module

public import BeyondBox.SymmetricCover.Borel
public import BeyondBox.SymmetricCover.WeightedCells
public import BeyondBox.SymmetricCover.TernaryMass

/-!
# Ternary Haar contributions and their summation by depth
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Measure
open scoped Classical

namespace BeyondBox.SymmetricCover

open scoped ENNReal PadicBorel

theorem ternary_prime : Prime (3 : ℤ_[3]) := by
  simpa using (PadicInt.prime_p : Prime ((3 : ℕ) : ℤ_[3]))

theorem ternary_local (z : ℤ_[3]) (h : ¬(3 : ℤ_[3]) ∣ z) : IsUnit z :=
  padic_local z h

def mixedCell (h : ℕ) (r : ℤ_[3]) (z : ℤ_[3] × ℤ_[3]) :=
  slopeContribution 3 (residueAt (3 * h) r \ specialAt h r) (4 * (3 * h) + 2) z +
  slopeContribution 3 (specialAt h r) (4 * (3 * h) + 6) z

def broadCell (k : ℕ) (z : ℤ_[3] × ℤ_[3]) :=
  if k % 3 = 0 then mixedCell (k / 3) 1 z + mixedCell (k / 3) (-1) z
  else slopeContribution 3 (shell 3 0 k) (4 * k - 2) z

def deepLoss (l : ℕ) :=
  if l = 1 then 16 else if l = 2 then 20 else 12 + 6 * ((3 + l) / 2)

def deepCell (l : ℕ) := slopeContribution 3 (contactAt ℤ_[3] l) (deepLoss l)

def middleCell (z : ℤ_[3] × ℤ_[3]) := mixedCell 1 (-1) z + ∑' n, deepCell (n + 1) z

def baseCell (z : ℤ_[3] × ℤ_[3]) :=
  contribution (ball (3 : ℤ_[3]) 0 1 ×ˢ unitSet (3 : ℤ_[3])) 1 z +
  contribution (unitSet (3 : ℤ_[3]) ×ˢ ball (3 : ℤ_[3]) 0 1) 1 z

def ternaryTable (z : ℤ_[3] × ℤ_[3]) :=
  baseCell z + slopeContribution 3 (shell 3 0 1) 0 z +
    slopeContribution 3 (shell 3 0 2) 6 z + middleCell z + ∑' n, broadCell (n + 4) z

variable
    (μ : Measure ℤ_[3]) [IsProbabilityMeasure μ] [IsAddRightInvariant μ]

private theorem slice {s : Set ℤ_[3]} {b : ℝ} {k : ℕ} (l : ℕ)
    (h : Cylinder (3 : ℤ_[3]) s ∧
      (2 / 3 : ℝ) * (slopeLaw μ).mass s = b * (3⁻¹ : ℝ) ^ k) :
    IntegralEq (μ.prod μ) (slopeContribution 3 s l) (b * weighted 3 k l) := by
  apply slope_residue_integral μ h.1 b
  norm_num
  simpa only [one_div] using h.2

theorem mixed_integral {h : ℕ} {r : ℤ_[3]} (hr : r ^ 2 = 1) (hh : 0 < h) :
    IntegralEq (μ.prod μ) (mixedCell h r) (4 / 9 * average 3 (3 * h)) := by
  have h₁ := slice μ (4 * (3 * h) + 2)
    (ordinary_mass (slopeLaw μ) ternary_prime ternary_local hr hh)
  have h₂ := slice μ (4 * (3 * h) + 6)
    (lift_mass (slopeLaw μ) ternary_prime ternary_local hr hh)
  exact (h₁.add h₂).congr (fun _ => rfl) (by unfold average; ring)

theorem broad_integral {k : ℕ} (hk : 4 ≤ k) :
    IntegralEq (μ.prod μ) (broadCell k) (8 / 9 * largeK 3 k) := by
  by_cases h : k % 3 = 0
  · have h' : 0 < k / 3 := by omega
    have h₁ := mixed_integral μ (r := 1) (by norm_num) h'
    have h₂ := mixed_integral μ (r := -1) (by norm_num) h'
    exact (h₁.add h₂).congr (fun _ => by rw [broadCell, ite_eq_left h])
      (by rw [largeK, ite_eq_left h, show 3 * (k / 3) = k by omega]; ring)
  · rw [largeK, ite_eq_right h]
    have he : broadCell k = slopeContribution 3 (shell 3 0 k) (4 * k - 2) := by
      funext z
      rw [broadCell, ite_eq_right h]
    rw [he]
    exact slice μ _ (ternary_shell (slopeLaw μ) ternary_prime ternary_local (by omega))

theorem deep_integral {l : ℕ} (hl : 0 < l) :
    IntegralEq (μ.prod μ) (deepCell l) (8 / 9 * weighted 3 (3 + l) (deepLoss l)) :=
  slice μ _ (contact_mass (slopeLaw μ) ternary_prime ternary_local hl)

theorem middle_integral :
    IntegralEq (μ.prod μ) middleCell
      (8 / 9 * (average 3 3 / 2 + weighted 3 4 16 + weighted 3 5 20 +
        ∑' n : ℕ, deepJ 3 (n + 6))) := by
  have hj (n : ℕ) : IntegralEq (μ.prod μ) (deepCell (n + 3)) (8 / 9 * deepJ 3 (n + 6)) := by
    have he := deep_integral μ (by omega : 0 < n + 3)
    rw [deepLoss, ite_eq_right (by omega : n + 3 ≠ 1), ite_eq_right (by omega : n + 3 ≠ 2),
      show 3 + (n + 3) = n + 6 by omega] at he
    exact he
  have h₁ := mixed_integral μ (r := -1) (by norm_num) (by decide : 0 < 1)
  have h₂ := deep_integral μ (by decide : 0 < 1)
  have h₃ := deep_integral μ (by decide : 0 < 2)
  have h₄ := IntegralEq.tsum hj
    ((j_progression (by norm_num : (1 : ℝ) < 3)).summable.mul_left (8 / 9))
  apply (h₁.add (h₂.add (h₃.add h₄))).congr
  · intro z
    rw [middleCell,
      tsum_eq_zero_add' (f := fun n => deepCell (n + 1) z) CompleteLattice.summable,
      tsum_eq_zero_add' (f := fun n => deepCell (n + 2) z) CompleteLattice.summable]
  · rw [tsum_mul_left, show deepLoss 1 = 16 by decide, show deepLoss 2 = 20 by decide]
    norm_num
    ring

theorem base_integral : IntegralEq (μ.prod μ) baseCell (4 / 9) := by
  have hm : MeasurableSet (ball (3 : ℤ_[3]) 0 1) := by
    simpa using (padic_ball_measurable (0 : ℤ_[3]) 1)
  have hu : MeasurableSet (unitSet (3 : ℤ_[3])) := by
    simpa using (unitSet_measurable (q := 3))
  have hb : μ.real (ball (3 : ℤ_[3]) 0 1) = 1 / 3 := by
    convert padic_residue_mass μ 0 1 using 1; norm_num
  have hU : μ.real (unitSet (3 : ℤ_[3])) = 2 / 3 := by
    convert unit_mass μ using 1; norm_num
  have ep (s t : Set ℤ_[3]) :
      (μ.prod μ).real (s ×ˢ t) = μ.real s * μ.real t := by
    rw [measureReal_def, prod_prod, ENNReal.toReal_mul]
    rfl
  have h₁ := IntegralEq.contribution (μ := μ.prod μ) (hm.prod hu) zero_le_one
  have h₂ := IntegralEq.contribution (μ := μ.prod μ) (hu.prod hm) zero_le_one
  exact (h₁.add h₂).congr (fun _ => rfl) (by rw [ep, ep, hb, hU]; norm_num)

theorem ternary_table_integral : IntegralEq (μ.prod μ) ternaryTable rawThree := by
  have h₁ := slice μ 0 (ternary_shell (slopeLaw μ) ternary_prime ternary_local (by decide : 0 < 1))
  have h₂ := slice μ 6 (ternary_shell (slopeLaw μ) ternary_prime ternary_local (by decide : 0 < 2))
  have h₃ := middle_integral μ
  have h₄ := IntegralEq.tsum (fun n => broad_integral μ (by omega : 4 ≤ n + 4))
    ((k_progression (by norm_num : (1 : ℝ) < 3)).summable.mul_left (8 / 9))
  apply (((((base_integral μ).add h₁).add h₂).add h₃).add h₄).congr (fun _ => rfl)
  rw [tsum_mul_left, rawThree]
  ring

end BeyondBox.SymmetricCover
