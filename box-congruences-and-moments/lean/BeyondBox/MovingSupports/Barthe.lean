module

public import BeyondBox.MovingSupports.Moment
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.StdBasis
public import BeyondBox.MovingSupports.Affine

/-!
# Radial isotropy and dual hyperplane witnesses
-/

@[expose] public section


noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MovingSupports

variable {k : ℕ}

/-- Evaluation vectors after an invertible real change of basis and
pointwise rescaling. -/
def radial (g : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)) (c : ℝ) (x : Fin k → ℚ) :=
  c • g (fun j ↦ (x j : ℝ))

/-- The uniform-weight rational specialization of Barthe's theorem
on radial isotropic position. Every nonempty proper subspace has
strictly less than the allowed mass by the hyperplane hypothesis. -/
def Barthe : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (k : ℕ), 0 < k → ∀ v : A → Fin k → ℚ,
    (∀ x, v x ≠ 0) →
    (∀ L : (Fin k → ℚ) →ₗ[ℚ] ℚ, L ≠ 0 →
      k * (univ.filter (fun x ↦ L (v x) = 0)).card < Fintype.card A) →
    ∃ (g : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)) (c : A → ℝ),
    let u := fun x ↦ radial g (c x) (v x)
    (∀ x, pair (u x) (u x) = 1) ∧
    ∀ z, pair z z = 1 → (∑ x, pair (u x) z ^ 2) = (Fintype.card A : ℝ)/k

private theorem expand_linear {K : Type} [Field K] (L : (Fin k → K) →ₗ[K] K)
    (x : Fin k → K) : (∑ j, x j * L (Pi.single j 1)) = L x := by
  have he : (∑ j, x j • (Pi.single j 1 : Fin k → K)) = x := by
    ext i
    simp [Pi.single_apply]
  simp_rw [← smul_eq_mul, ← map_smul, ← map_sum]
  rw [he]

private def extendRat (L : (Fin k → ℚ) →ₗ[ℚ] ℚ) : (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j, x j * (L (Pi.single j 1) : ℝ)
  map_add' := by intros; simp [add_mul,sum_add_distrib]
  map_smul' := by intros; simp [mul_sum,mul_assoc]

private theorem extendRat_apply (L : (Fin k → ℚ) →ₗ[ℚ] ℚ) (x : Fin k → ℚ) :
    extendRat L (fun j ↦ (x j : ℝ)) = (L x : ℝ) := by
  change (∑ j, (x j : ℝ) * (L (Pi.single j 1) : ℝ)) = _
  rw [← expand_linear L x]
  push_cast
  rfl

theorem radial_witness (g : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))
    {L : (Fin k → ℚ) →ₗ[ℚ] ℚ} (hL : L ≠ 0) :
    ∃ z : Fin k → ℝ, pair z z = 1 ∧
      ∀ (x : Fin k → ℚ) (c : ℝ), L x = 0 → pair (radial g c x) z = 0 := by
  let F := (extendRat L).comp g.symm.toLinearMap
  let y : Fin k → ℝ := fun j ↦ F (Pi.single j 1)
  have hy (x : Fin k → ℝ) : pair x y = F x := expand_linear F x
  have hF (x : Fin k → ℚ) : F (g fun j ↦ (x j : ℝ)) = (L x : ℝ) := by
    simp [F,extendRat_apply]
  have hne : y ≠ 0 := by
    intro he
    apply hL
    apply LinearMap.ext
    intro x
    have h := (hy _).trans (hF x)
    rw [he] at h
    simpa [pair] using h.symm
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hpos : 0 < pair y y := sum_pos' (fun _ _ ↦ mul_self_nonneg _)
    ⟨i,mem_univ _,mul_self_pos.mpr hi⟩
  let t := (Real.sqrt (pair y y))⁻¹
  have hs (x) : pair x (t • y) = t * pair x y := by
    unfold pair
    rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ by simp [mul_left_comm]
  refine ⟨t • y,?_,?_⟩
  · rw [hs,pair_comm,hs,← mul_assoc,← sq]
    unfold t
    rw [inv_pow,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']
  intro x c hx
  rw [hs,hy,radial,map_smul,hF,hx]
  simp

end BeyondBox.MovingSupports

end

/-!
## A transverse equation retaining every rational linear test
-/


noncomputable section

open Finset
open scoped Classical BigOperators

namespace BeyondBox.MovingSupports

private theorem budget {m H p : ℝ} (hm : 0 < m) (hH : 0 < H)
    (hp : 8*H ≤ p) :
    let t := m / (2*H*p)
    let d := 1/p
    m * (2*m / (32*H^2*p) * d) + t*(m*d^2) < t^2 := by
  intro t d
  have hp' : 0 < p := (by positivity : 0 < 8*H).trans_le hp
  have ht : 0 < t := by unfold t; positivity
  have h1 : m * (2*m / (32*H^2*p) * d) = t^2 / 4 := by
    unfold t d
    field_simp
    ring
  have h2 : m*d^2 ≤ t/4 := by
    unfold t d
    field_simp
    linarith
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left h2 ht.le]

variable {A : Type} [Fintype A] [Nonempty A] {k N p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 800000 in
/-- Light residue classes and small rational hyperplane occupancy suffice.
Only one nonzero tangent direction at each residue is required. -/
theorem affine_select (hb : Barthe) {H : ℝ} (hk : 0 < k) (hh : (k:ℝ) ≤ H)
    (hp : 8*H ≤ (p:ℝ))
    (r v : A → Fin N → ZMod p) (hv : ∀ x, v x ≠ 0)
    (hm : ∀ x, ((univ.filter (fun y ↦ r x = r y)).card : ℝ) ≤
      2*Fintype.card A / (32*H^2*p))
    (u : A → Fin k → ℚ) (hu : ∀ x, u x ≠ 0)
    (hs : ∀ L : (Fin k → ℚ) →ₗ[ℚ] ℚ, L ≠ 0 →
      k * (univ.filter (fun x ↦ L (u x) = 0)).card < Fintype.card A) :
    ∃ w : Coeff N p, w ≠ 0 ∧ ∀ L : (Fin k → ℚ) →ₗ[ℚ] ℚ, L ≠ 0 →
      ∃ x, onPlane r w x ∧ crosses v w x ∧ L (u x) ≠ 0 := by
  obtain ⟨g,c,hunit,hiso⟩ := hb A k hk u hu hs
  let U (x : A) := radial g (c x) (u x)
  have hH : (1:ℝ) ≤ H := le_trans (by exact_mod_cast hk) hh
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have hm' : 0 < (Fintype.card A : ℝ) := by positivity
  have hp' : 0 < (p:ℝ) := (show 0 < 8*H by positivity).trans_le hp
  let t := (Fintype.card A : ℝ)/(2*H*p)
  have ht : 0 < t := by unfold t; positivity
  have hmc (x : A) : ((@Finset.filter A (fun y ↦ r x = r y)
      (fun _ ↦ Classical.propDecidable _) univ).card : ℝ) ≤ 2*Fintype.card A / (32*H^2*p) := by
    have he : @Finset.filter A (fun y ↦ r x = r y)
        (fun _ ↦ Classical.propDecidable _) univ = univ.filter (fun y ↦ r x = r y) := by
      ext y
      simp
    rw [he]
    exact hm x
  obtain ⟨w,hw,hkeep⟩ := select_equation (onPlane r) (crosses v) U hunit ht
    (show 0 ≤ (1:ℝ)/p by positivity) (fun x y ↦ r x = r y)
    (plane_indep r) (plane_equal r) hmc (fun x ↦ (plane_loss r v (hv x)).le)
    (budget hm' hH' hp)
  have hw' : w ≠ 0 := by
    intro hz
    have he : lost (onPlane r) (crosses v) w = Fintype.card A := by
      simp [hz,lost,bit,onPlane,crosses]
    rw [he] at hw
    have h1 : 1 ≤ 2*H*(p:ℝ) := one_le_mul_of_one_le_of_one_le (by linarith only [hH])
      (by linarith only [hH,hp])
    exact hw.not_ge (div_le_self hm'.le h1)
  refine ⟨w,hw',?_⟩
  intro L hL
  obtain ⟨z,hz,hz'⟩ := radial_witness g hL
  have hlarge : 2*t ≤ (1:ℝ)/p * ∑ x, pair (U x) z ^ 2 := by
    rw [show (∑ x, pair (U x) z ^ 2) = (Fintype.card A : ℝ)/k from hiso z hz]
    unfold t
    field_simp
    exact hh
  obtain ⟨x,hx,hv',hne⟩ := hkeep z hz hlarge
  exact ⟨x,hx,hv',fun h ↦ hne (hz' _ _ h)⟩

end BeyondBox.MovingSupports

end
