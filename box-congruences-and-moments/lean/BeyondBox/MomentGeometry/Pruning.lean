module

public import BeyondBox.MomentGeometry.Gram
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Deletion of high-leverage sites by a determinant potential
-/

@[expose] public section

noncomputable section

section

open Finset Matrix
open scoped Classical

namespace BeyondBox.MomentGeometry.Selection

variable {X I : Type} [Fintype I] [DecidableEq I] [DecidableEq X]
  {v : X → I → ℝ} {S : Finset X} {T : Matrix I I ℝ} {η : ℝ}

def covariance (v : X → I → ℝ) (S : Finset X) :=
  ∑ x ∈ S, vecMulVec (v x) (v x)

def score (v : X → I → ℝ) (S : Finset X) := (covariance v S).det

def column (v : X → I → ℝ) (T : Matrix I I ℝ) (x : X) := T *ᵥ v x

def White (v : X → I → ℝ) (S : Finset X) (T : Matrix I I ℝ) :=
  covariance (column v T) S = 1

omit [DecidableEq X] in
theorem change_basis (v : X → I → ℝ) (S : Finset X) (T : Matrix I I ℝ) :
    score (column v T) S = T.det ^ 2 * score v S := by
  have h : covariance (column v T) S = T * covariance v S * T.transpose := by
    simp only [covariance,column,Matrix.mul_sum,Matrix.sum_mul,
      mul_vecMulVec,vecMulVec_mul,vecMul_transpose]
  rw [score,h,det_mul,det_mul,det_transpose,score]
  ring

theorem removed {x : X} (hx : x ∈ S) (h : White v S T) :
    score v (S.erase x) =
      (1 - ∑ i, (column v T x i)^2) * score v S := by
  let w := column v T
  have hunit : T.det ^ 2 * score v S = 1 := by
    rw [← change_basis,score,h,det_one]
  have hs : covariance w (S.erase x) = 1 - vecMulVec (w x) (w x) := by
    apply eq_sub_iff_add_eq.mpr
    exact (sum_erase_add _ (fun y => vecMulVec (w y) (w y)) hx).trans h
  have he : 1 - vecMulVec (w x) (w x) =
      (1 : Matrix I I ℝ) + replicateCol Unit (-w x) * replicateRow Unit (w x) := by
    ext i j
    simp [sub_eq_add_neg,Matrix.mul_apply,vecMulVec_apply]
  have hv : T.det ^ 2 * score v (S.erase x) = 1 - ∑ i, (w x i)^2 := by
    rw [← change_basis,score,hs,he,det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct,sq,sub_eq_add_neg]
  change _ = (1 - ∑ i, (w x i)^2) * _
  rw [← hv,mul_right_comm,hunit,one_mul]

omit [DecidableEq X] in
theorem normalized (h : White v S T) (hl : ∀ x ∈ S, ∀ i, (column v T x i)^2 ≤ η) :
    Frame (fun x : S => column v T x.val) η := by
  refine ⟨fun i j => ?_,fun x => hl _ x.property⟩
  have he := congrArg (fun A : Matrix I I ℝ => A i j) h
  simp only [covariance,Matrix.sum_apply,Matrix.vecMulVec_apply,Matrix.one_apply] at he
  rw [← sum_attach] at he
  exact he

variable [Fintype X]

/-- The hypotheses on all nearly-full subsets are consequences of
integrality and the independent proper-section bound on the support. -/
structure Resilience (v : X → I → ℝ) (η : ℝ) (J : ℕ) : Prop where
  cap : η ≤ 1
  rank : ∀ S : Finset X, Fintype.card X ≤ S.card + J →
    1 ≤ score v S ∧ ∃ T, White v S T
  budget : (1-η)^J * score v univ < 1

theorem prune {J : ℕ} (H : Resilience v η J) :
    ∃ (S : Finset X) (T : Matrix I I ℝ), White v S T ∧
      Frame (fun x : S => column v T x.val) η := by
  by_contra bad
  have step (n : ℕ) (hn : n ≤ J) :
      ∃ S : Finset X, Fintype.card X ≤ S.card + n ∧
        score v S ≤ (1-η)^n * score v univ := by
    induction n with
    | zero => exact ⟨univ,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨S,hS,hs⟩ := ih (by omega)
      obtain ⟨hl,T,ht⟩ := H.rank S (by omega)
      have hb : ¬ ∀ x ∈ S, ∀ i, (column v T x i)^2 ≤ η :=
        fun h => bad ⟨S,T,ht,normalized ht h⟩
      push Not at hb
      obtain ⟨x,hx,i,hi⟩ := hb
      refine ⟨S.erase x,by rw [card_erase_of_mem hx]; omega,?_⟩
      rw [removed hx ht,pow_succ',mul_assoc]
      have hh := hi.trans_le (single_le_sum (fun j _ => sq_nonneg (column v T x j)) (mem_univ i))
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hh.le _) (zero_le_one.trans hl)).trans
        (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr H.cap))
  obtain ⟨S,hS,hs⟩ := step J le_rfl
  exact H.budget.not_ge ((H.rank S hS).1.trans hs)

end BeyondBox.MomentGeometry.Selection

end

/-!
## Integral columns and normalized evaluations on every large subset
-/

section

open Finset Matrix Module
open scoped Classical

namespace BeyondBox.MomentGeometry.Selection

variable {X I : Type} [Fintype I] [DecidableEq I] {v : X → I → ℝ}
  {S : Finset X}

def evaluations (v : X → I → ℝ) (S : Finset X) (i : I) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun x => v x.val i

/-- Normalize in the span of the evaluation columns, which need not
be the full Euclidean space of functions on the sites. -/
theorem white_of_independent (h : LinearIndependent ℝ (evaluations v S)) :
    ∃ T, White v S T := by
  let V := Submodule.span ℝ (Set.range (evaluations v S))
  have hd : finrank ℝ V = Fintype.card I := finrank_span_eq_card h
  let e := (finCongr hd).trans (Fintype.equivFin I).symm
  let b := (stdOrthonormalBasis ℝ V).reindex e
  have hm (i : I) : ∃ w : I → ℝ, ∑ j, w j • evaluations v S j = (b i).val :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (b i).property
  choose w hw using hm
  let T : Matrix I I ℝ := Matrix.of w
  have he (i : I) (x : S) : column v T x.val i = (b i).val x := by
    have h' := congrArg (EuclideanSpace.proj (𝕜 := ℝ) x) (hw i)
    rw [map_sum] at h'
    simp only [map_smul,smul_eq_mul] at h'
    exact h'
  refine ⟨T,?_⟩
  unfold White
  ext i j
  simp only [covariance,Matrix.sum_apply,vecMulVec_apply,Matrix.one_apply]
  rw [← sum_attach]
  simp only [he]
  have h' := orthonormal_iff_ite.mp b.orthonormal j i
  change inner ℝ (b j).val (b i).val = _ at h'
  simp only [PiLp.inner_apply,RCLike.inner_apply,RCLike.conj_to_real] at h'
  simp only [eq_comm] at h' ⊢
  exact h'

theorem integer_score (h : ∀ x i, ∃ z : ℤ, v x i = z) :
    ∃ z : ℤ, score v S = z := by
  choose z hz using h
  let M : Matrix I I ℤ := ∑ x ∈ S, vecMulVec (z x) (z x)
  have he : (Int.castRingHom ℝ).mapMatrix M = covariance v S := by
    ext i j
    simp [M,covariance,Matrix.sum_apply,vecMulVec_apply,hz]
  exact ⟨M.det,by rw [score,← he,← RingHom.map_det]; rfl⟩

theorem rank_bound (h : ∀ x i, ∃ z : ℤ, v x i = z)
    (hi : LinearIndependent ℝ (evaluations v S)) :
    1 ≤ score v S ∧ ∃ T, White v S T := by
  obtain ⟨T,hT⟩ := white_of_independent hi
  have h₀ : 0 < T.det ^ 2 * score v S := by
    rw [← change_basis,score,hT,det_one]
    exact zero_lt_one
  have hp := pos_of_mul_pos_right h₀ (sq_nonneg _)
  obtain ⟨n,hn⟩ := integer_score (S := S) h
  refine ⟨?_,T,hT⟩
  rw [hn] at hp ⊢
  have : 0 < n := by exact_mod_cast hp
  exact_mod_cast (show 1 ≤ n by omega)

end BeyondBox.MomentGeometry.Selection

end
