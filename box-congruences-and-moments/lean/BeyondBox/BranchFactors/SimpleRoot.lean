module

public import BeyondBox.BranchFactors.Discs
public import Mathlib.Algebra.Polynomial.Roots
public import BeyondBox.BranchFactors.Descent
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Lifting a simple residue of a polynomial over the p-adic integers
-/

@[expose] public section

noncomputable section

section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.BranchFactors

variable {p : ℕ} [hp : Fact p.Prime] {P : Polynomial ℤ_[p]}

def SimpleReduction (P : Polynomial ℤ_[p]) : Prop :=
  ∀ t, ‖P.eval t‖ < 1 → ‖P.derivative.eval t‖ = 1

theorem radius_lt_one (n : ℕ) : radius p (n+1) < 1 := by
  refine (radius_mono (show 1 ≤ n+1 by omega)).trans_lt ?_
  have h : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  simpa [radius] using inv_lt_one_of_one_lt₀ h

theorem eval_lipschitz (P : Polynomial ℤ_[p]) (x y : ℤ_[p]) :
    ‖P.eval x - P.eval y‖ ≤ ‖x-y‖ := by
  obtain ⟨d,hd⟩ := sub_dvd_eval_sub x y P
  rw [hd,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)

/-- In the simple root disc the absolute value of a polynomial is exactly
the distance to the lifted root. -/
theorem eval_eq_distance {t z : ℤ_[p]} (hz : P.eval z = 0)
    (hd : ‖P.derivative.eval z‖ = 1) (h : ‖t-z‖ < 1) :
    ‖P.eval t‖ = ‖t-z‖ := by
  obtain ⟨Q,hq⟩ := dvd_iff_isRoot.mpr (show IsRoot P z from hz)
  have h₁ : ‖Q.eval z‖ = 1 := by simpa [hq,derivative_mul] using hd
  have h₂ : ‖Q.eval t - Q.eval z‖ < ‖Q.eval z‖ :=
    (eval_lipschitz Q t z).trans_lt (h.trans_eq h₁.symm)
  have h₃ : ‖Q.eval t‖ = ‖Q.eval z‖ :=
    Padic.norm_eq_of_norm_sub_lt_right
      (z1 := (↑(Q.eval t):ℚ_[p])) (z2 := (↑(Q.eval z):ℚ_[p])) h₂
  rw [hq,eval_mul,eval_sub,eval_X,eval_C,norm_mul,h₃,h₁,mul_one]

namespace SimpleReduction

variable (h : SimpleReduction P)
include h

theorem ne_zero : P ≠ 0 := by
  intro he
  subst P
  have ht := h 0 (by simp)
  simp at ht

theorem lift {t : ℤ_[p]} (ht : ‖P.eval t‖ < 1) :
    ∃ z ∈ P.roots.toFinset, ‖t-z‖ = ‖P.eval t‖ ∧
      ∀ w ∈ P.roots.toFinset, ‖w-t‖ < 1 → w = z := by
  have hd := h t ht
  have hh : ‖P.aeval t‖ < ‖P.derivative.aeval t‖ ^ 2 := by
    change ‖P.eval t‖ < ‖P.derivative.eval t‖ ^ 2
    rw [hd,one_pow]
    exact ht
  obtain ⟨z,hz,hzt,hz',hu⟩ := hensels_lemma hh
  have he : P.eval z = 0 := hz
  change ‖z-t‖ < ‖P.derivative.eval t‖ at hzt
  change ‖P.derivative.eval z‖ = ‖P.derivative.eval t‖ at hz'
  rw [hd,norm_sub_rev] at hzt
  refine ⟨z,Multiset.mem_toFinset.mpr ((mem_roots h.ne_zero).mpr he),
    (eval_eq_distance he (hz'.trans hd) hzt).symm,?_⟩
  intro w hw hw'
  exact hu w ((mem_roots h.ne_zero).mp (Multiset.mem_toFinset.mp hw))
    (hw'.trans_eq hd.symm)

theorem depth_iff (n : ℕ) (t : ℤ_[p]) : ‖P.eval t‖ ≤ radius p (n+1) ↔
    ∃ z ∈ P.roots.toFinset, ‖t-z‖ ≤ radius p (n+1) := by
  constructor
  · intro ht
    obtain ⟨z,hz,he,_⟩ := h.lift (ht.trans_lt (radius_lt_one n))
    exact ⟨z,hz,he.le.trans ht⟩
  · rintro ⟨z,hz,h₁⟩
    have he : P.eval z = 0 := (mem_roots h.ne_zero).mp (Multiset.mem_toFinset.mp hz)
    have hd := h z (by rw [he,norm_zero]; exact zero_lt_one)
    rw [eval_eq_distance he hd (h₁.trans_lt (radius_lt_one n))]
    exact h₁

end SimpleReduction

end BeyondBox.BranchFactors

end

/-!
## Uniform p-adic precision from local analytic charts
-/

section

open Finset Polynomial Metric
open scoped Classical

namespace BeyondBox.BranchFactors

variable {p : ℕ} [Fact p.Prime] {L Γ τ V : Type*} [Field L]

/-- A local description on an affine integral coordinate chart. The domain
omits the zero set of the reduced form P. The analytic neighbourhoods,
including those centred at a zero of P, cover the full p-adic integers. -/
structure Patches (p : ℕ) [Fact p.Prime] (τ V : Type*) (L : Type*) [Field L] (Γ : Type*) where
  ι : ℚ_[p] →+* L
  label : τ → V
  t : τ → ℤ_[p]
  P : Polynomial ℤ_[p]
  nz : ∀ x, P.eval (t x) ≠ 0
  exponent : ℕ
  pos : 0 < exponent
  patch : ∀ a : ℤ_[p], ∃ U : Set ℤ_[p], IsOpen U ∧ a ∈ U ∧
    ((∀ x y, t x ∈ U → t y ∈ U → label x = label y) ∨
      (P.eval a = 0 ∧ ∃ (J : Type) (A : PowerCharts L J exponent) (D : Symmetries A ι Γ),
        ∀ x y, t x ∈ U → t y ∈ U →
          D.Related ((t x:ℚ_[p]) - a) ((t y:ℚ_[p]) - a) → label x = label y))

namespace Patches

variable (B : Patches p τ V L Γ)

theorem common_radius {U : ℤ_[p] → Set ℤ_[p]}
    (ho : ∀ a, IsOpen (U a)) (hu : ∀ a, a ∈ U a) :
    ∃ b : ℕ, ∀ x y : ℤ_[p], ‖y-x‖ ≤ radius p b → ∃ a, x ∈ U a ∧ y ∈ U a := by
  obtain ⟨δ,hδ,h⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho
    (fun a _ => Set.mem_iUnion.mpr ⟨a,hu a⟩)
  obtain ⟨b,hb⟩ := PadicInt.exists_pow_neg_lt p hδ
  refine ⟨b,fun x y hy => ?_⟩
  obtain ⟨a,ha⟩ := h x (Set.mem_univ _)
  exact ⟨a,ha (mem_ball_self hδ),ha (mem_ball.mpr (by rw [dist_eq_norm]; exact hy.trans_lt hb))⟩

theorem root_bound (x : τ) {a : ℤ_[p]} (ha : B.P.eval a = 0) (b : ℕ) :
    radius p ((B.P.eval (B.t x)).valuation + b) ≤ ‖(B.t x:ℚ_[p]) - a‖ := by
  refine (radius_mono (Nat.le_add_right _ _)).trans ?_
  have ht := eval_lipschitz B.P (B.t x) a
  rw [ha,sub_zero,PadicInt.norm_eq_zpow_neg_valuation (B.nz x)] at ht
  exact ht

theorem exists_atlas :
    ∃ A : Atlas p τ V L Γ, A.label = B.label ∧
      A.depth = (fun x => (B.P.eval (B.t x)).valuation) ∧
      A.distance = (fun x y => ‖B.t y-B.t x‖) := by
  choose U ho hu h using B.patch
  obtain ⟨b,hb⟩ := common_radius ho hu
  refine ⟨⟨B.ι,B.label,fun x => (B.P.eval (B.t x)).valuation,
    fun x y => ‖B.t y-B.t x‖,b,B.exponent,B.pos,?_⟩,rfl,rfl,rfl⟩
  intro x y hxy
  obtain ⟨a,hx,hy⟩ := hb (B.t x) (B.t y) hxy
  rcases h a with hc|⟨ha,J,A,D,hd⟩
  · exact Or.inl (hc x y hx hy)
  · refine Or.inr ⟨_,(B.t y:ℚ_[p]) - a,?_,B.root_bound x ha b,J,A,D,hd x y hx hy⟩
    rw [sub_sub_sub_cancel_right]
    exact le_rfl

theorem precision :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ x y,
      ‖B.t y-B.t x‖ ≤ radius p ((B.P.eval (B.t x)).valuation + c) → B.label x = B.label y := by
  obtain ⟨A,hl,hd,ht⟩ := B.exists_atlas
  simpa only [hl,hd,ht] using A.precision

end Patches

end BeyondBox.BranchFactors

end
