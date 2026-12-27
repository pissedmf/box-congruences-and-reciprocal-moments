module

public import BeyondBox.TwistParameters.Plane

/-!
# Assembling a divisibility test from angular sectors and residue classes
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.TwistParameters

namespace Plane

variable {V : Type*} {B : Finset V} {part : V → ℕ} {f : ℕ → V → Prop}
  {e : ℕ × ℕ} {g : ℕ → ℕ → ℝ} {Y P C L : ℝ}

def passing (B : Finset V) (part : V → ℕ) (f : ℕ → V → Prop) (e : ℕ × ℕ) :=
  B.filter fun v => e.1 * e.2 ∣ part v ∧ f e.1 v

lemma passing_count : block B part f e = ((passing B part f e).card : ℝ) := by
  have he (v : V) : (if e.1 * e.2 ∣ part v then bit (f e.1 v) else 0) =
      if e.1 * e.2 ∣ part v ∧ f e.1 v then (1:ℝ) else 0 := by
    by_cases h : e.1 * e.2 ∣ part v <;> simp [bit, h]
  unfold block passing
  simp_rw [he]
  simp

/-- A finite geometric subdivision for one test. Each integer vector has one
owner. The entries m i t are local masses in the residue of cell i and exact
stratum t. The sectors do not change the residue masses. -/
structure Grid (B : Finset V) (part : V → ℕ) (f : ℕ → V → Prop)
    (g : ℕ → ℕ → ℝ) (e : ℕ × ℕ) (Y P C : ℝ) where
  q : ℕ
  cells : Finset ℕ
  points : ℕ → Finset Pair
  area : ℕ → ℝ
  m : ℕ → ℕ → ℝ
  owner : V → ℕ
  ordinary : ∀ i ∈ cells, Ordinary (points i) q (Y * area i) P C
  maps : ∀ v ∈ passing B part f e, owner v ∈ cells
  correspondence : ∀ i ∈ cells,
    ↥((passing B part f e).filter fun v => owner v = i) ≃ ↥(primitive (points i))
  mass : ∀ i ∈ cells, HasSum (m i) (residueMass q)
  integral : ∀ t, (if e.1 * e.2 ∣ t then g e.1 t else 0) =
    ∑ i ∈ cells, area i * m i t

/-- From pointwise correspondence and area disintegration to exactly the two
sums used by the primitive estimate. -/
theorem Grid.tiling (G : Grid B part f g e Y P C) {size : ℝ}
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hc : (G.cells.card : ℝ) ≤ size) :
    Tiling (block B part f e) (Y * weight g e) P C size := by
  refine ⟨G.cells, fun i => tile (G.points i) G.q (Y * G.area i),
    hc, fun i hi => (G.ordinary i hi).regular hC hP, ?_, ?_⟩
  · have h := sum_fiberwise_of_maps_to G.maps (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    rw [passing_count, ← h]
    refine sum_congr rfl fun i hi => ?_
    rw [primitive_eq]
    exact Nat.cast_inj.mpr (by simpa using Fintype.card_congr (G.correspondence i hi))
  · have hs (i : ℕ) (hi : i ∈ G.cells) :
        Summable fun t => G.area i * G.m i t := (G.mass i hi).summable.mul_left _
    simp_rw [weight, G.integral]
    rw [Summable.tsum_finsetSum hs, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [tsum_mul_left, (G.mass i hi).tsum_eq, main_eq, mul_assoc]

/-- If M = O(L^a), and there are O(L^b) sectors, then there are at most
O(L^(b+2a+8)) sector and residue pairs per candidate. -/
lemma cell_bound {M q N : ℕ} {a b h k : ℝ}
    (hl : 1 ≤ L) (he : e ∈ cuts L) (hq : q = M * (e.1 * e.2)^2)
    (hm : (M : ℝ) ≤ h * L^a) (hn : (N : ℝ) ≤ k * L^b * (q : ℝ)^2)
    (hh : 0 ≤ h) (hk : 0 ≤ k) :
    (N : ℝ) ≤ k * h^2 * L ^ (b + 2*a + 8) := by
  have hx : 0 < L := by linarith
  obtain ⟨hi, hj⟩ := mem_product.mp he
  have hu : (e.1 : ℝ) ≤ L :=
    (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans (Nat.floor_le hx.le)
  have hv : (e.2 : ℝ) ≤ L :=
    (Nat.cast_le.mpr (mem_Icc.mp hj).2).trans (Nat.floor_le hx.le)
  have h1 : (q : ℝ) ≤ h * L^a * (L*L)^2 := by
    rw [hq]
    push_cast
    gcongr
  refine hn.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2)
    (by positivity)).trans_eq ?_)
  rw [Real.rpow_add hx, Real.rpow_add hx, mul_comm 2 a, Real.rpow_mul hx.le,
    Real.rpow_ofNat, Real.rpow_ofNat]
  ring

end Plane

end BeyondBox.TwistParameters
