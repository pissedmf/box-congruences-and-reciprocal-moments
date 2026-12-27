module

public import BeyondBox.SphereCaps.Inverse
public import BeyondBox.SphereCaps.Motion
public import BeyondBox.SphereBands.Cone
public import BoxMoments.Geometry.Height
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.LinearCombination

/-!
# Diagonal blowup and height comparison on the equal-norm locus
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments.Geometry BeyondBox.SphereBands MvPolynomial
open scoped Classical

namespace BeyondBox.SphereCaps

abbrev Multi (t : ℕ) := MvPolynomial (Fin t × Fin 3) ℂ

variable {t : ℕ} (Q : Form) (j : Fin t)

/-- The open set will be fixed before the common value or cap is chosen. -/
def ProperForm (P : Multi t) : Prop :=
  (∃ d, P.IsHomogeneous d) ∧ ∃ (v : Tuple t ℂ) (a : ℂ),
    (∀ i, Q.q (fun k => v (i,k)) = a) ∧ eval v P ≠ 0

def EqualPositive (v : Tuple t ℤ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ i, Q.q (fun k => (v (i,k) : ℝ)) = a

theorem equal_regular {v : Tuple t ℤ} (hv : EqualPositive Q v) :
    RegularBlocks (Q.grad (F := ℝ)) (fun i k => (v (i,k) : ℝ)) := by
  obtain ⟨a,ha,hq⟩ := hv
  apply regular_blocks (fun x h => by_contra fun hx => Q.grad_nonzero hx h)
  intro i l hi _
  have he := hq i
  rw [hi,Q.q_zero] at he
  exact (ha.ne he).elim

/-- The ambient dimension, the complete intersection equations, the
diagonal dimension, and the ordinary blowup correction. -/
def diagonalOrder (t : ℕ) : ℝ := (3 * (t : ℝ) - 1 - (t - 1 : ℝ)) - 2 - 1

theorem diagonal_order : diagonalOrder t = 2 * (t : ℝ) - 3 := by
  unfold diagonalOrder
  ring

/-- The coefficients on the resolution away from the smooth diagonal.
A row records the additional smooth discrepancy and pulled-back zero
sections of the cones encountered on the local charts. -/
structure Residual where
  r : ℕ
  n : ℕ
  blocks : Fin r → Fin n → ℕ
  orders : Fin r → Fin n → ℕ
  extra : Fin r → ℕ

def Residual.weight (R : Residual) (i : Fin R.r) : ℤ :=
  R.extra i + ∑ k, vertexDiscrepancy 3 (R.blocks i k) * R.orders i k

theorem Residual.nonneg (R : Residual) (i : Fin R.r) : 0 ≤ (R.weight i : ℝ) :=
  by
    unfold weight
    exact_mod_cast cone_nonnegative (k := 1) rfl (R.blocks i) (R.orders i) (R.extra i)

/-- Standard geometric data needed for the projective resolution. The
last field requires lifting off arbitrary proper closed subsets, without
any assertion about a height inequality or a count of sites. -/
structure Model (pairs : Datum → Prop) where
  Y : Datum
  allowed : pairs Y
  H : Y.Point → ℝ
  D : Y.Point → ℝ
  E : Y.Point → ℝ
  residual : Residual
  F : Y.Point → Fin residual.r → ℝ
  m : ℕ
  coordinates : Fin (m+1) → MvPolynomial (Fin t × Fin 3) ℤ
  C : ℝ
  empty : ∀ y, Y.count y = 0
  geometry : ∀ᶠ y in Y.generic,
    H y - D y - C ≤ E y ∧
    (∀ i, 0 ≤ F y i) ∧
    (canonicalDegree 3 t : ℝ) * H y + diagonalOrder t * E y +
      (∑ i, (residual.weight i : ℝ) * F y i) - C ≤ Y.canonical y
  lift : ∀ s ∈ Y.generic, ∃ P : Multi t, ProperForm Q P ∧
    ∀ v : Tuple t ℤ, EqualPositive Q v →
      RegularBlocks (Q.grad (F := ℝ)) (fun i k => (v (i,k) : ℝ)) →
      eval (fun i => (v i : ℂ)) P ≠ 0 → diff j v ≠ 0 ∧
      ∃ y ∈ s, H y = h v ∧ D y = h (diff j v) ∧
        Y.ample y ≤ BoxMoments.Metrics.projective (fun i => eval (primitive v) (coordinates i)) + C

variable {Q j} {pairs : Datum → Prop}

theorem Model.compare (M : Model Q j pairs) (hv : Truncated pairs) (ht : 6 < t) :
    ∃ (P : Multi t) (B : ℝ), ProperForm Q P ∧
      ∀ v : Tuple t ℤ, EqualPositive Q v → eval (fun i => (v i : ℂ)) P ≠ 0 →
        diff j v ≠ 0 ∧ ((t : ℝ)-6) * h v ≤ (2*(t : ℝ)-3) * h (diff j v) + B := by
  obtain ⟨N,hN⟩ := inverse_control M.coordinates M.C
  let η := ((N : ℚ) + 1)⁻¹
  have hη : 0 < η := by unfold η; positivity
  have hη' : (η : ℝ) = ((N : ℝ) + 1)⁻¹ := by simp [η]
  obtain ⟨A,hA⟩ := hv M.Y M.allowed η hη
  obtain ⟨P,hp,hl⟩ := M.lift _ (M.geometry.and hA)
  refine ⟨P,(2*(t : ℝ)-3)*M.C+M.C+1+A,hp,?_⟩
  intro v h₁ h₂
  obtain ⟨hd,y,⟨⟨he,hf,hk⟩,hb⟩,hH,hD,hi⟩ := hl v h₁ (equal_regular Q h₁) h₂
  refine ⟨hd,?_⟩
  have hne : v ≠ 0 := by intro hz; apply hd; funext i; simp [hz,diff]
  have ha := hi.trans (hN v hne)
  rw [← hH] at ha
  rw [M.empty,zero_add,hη'] at hb
  have hb' : M.Y.canonical y ≤ M.H y + 1 + A := by
    refine hb.trans (add_le_add_left ?_ _)
    exact (inv_mul_le_iff₀ (by positivity)).mpr ha
  have hF : 0 ≤ ∑ i, (M.residual.weight i : ℝ) * M.F y i :=
    sum_nonneg fun i _ => mul_nonneg (M.residual.nonneg i) (hf i)
  rw [adjunction (k := 1) rfl, diagonal_order] at hk
  push_cast at hk
  have ht' : (6 : ℝ) < t := by exact_mod_cast ht
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(t : ℝ)-3 by linarith)
  rw [← hH,← hD]
  linarith only [hb',hk,hF,he']

/-- The degree and constant of this relation are independent of the common
level. The comparison applies only on the resulting principal open. -/
def DifferenceBound (Q : Form) : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∃ (t : ℕ) (j : Fin t) (P : Multi t) (B : ℝ),
    ProperForm Q P ∧ ∀ v : Tuple t ℤ, EqualPositive Q v →
      eval (fun i => (v i : ℂ)) P ≠ 0 →
      diff j v ≠ 0 ∧ h v ≤ (2+ξ) * h (diff j v) + B

def Models (Q : Form) (pairs : Datum → Prop) :=
  ∀ t : ℕ, 6 < t → ∃ j : Fin t, Nonempty (Model Q j pairs)

theorem difference (hv : Truncated pairs) (hm : Models Q pairs) :
    DifferenceBound Q := by
  intro ξ hξ
  obtain ⟨t,ht⟩ := exists_nat_gt (6+9/ξ)
  have ht' : (6 : ℝ) < t := by linarith [show 0 < 9/ξ by positivity]
  have h₀ : 6 < t := by exact_mod_cast ht'
  obtain ⟨j,⟨M⟩⟩ := hm t h₀
  obtain ⟨P,B,hP,hh⟩ := M.compare hv h₀
  refine ⟨t,j,P,B/((t : ℝ)-6),hP,?_⟩
  intro v h₁ h₂
  obtain ⟨hd,hc⟩ := hh v h₁ h₂
  refine ⟨hd,?_⟩
  have hx : 9 ≤ ((t : ℝ)-6)*ξ := (div_le_iff₀ hξ).mp (by linarith)
  have hpos := sub_pos.mpr ht'
  apply le_of_mul_le_mul_left _ hpos
  rw [mul_add,mul_div_cancel₀ _ hpos.ne']
  linarith only [hc,mul_le_mul_of_nonneg_right hx (h_nonneg _ hd)]

end BeyondBox.SphereCaps
