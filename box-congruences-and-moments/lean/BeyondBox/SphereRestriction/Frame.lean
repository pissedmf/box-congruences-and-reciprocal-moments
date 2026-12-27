module

public import BeyondBox.SphereRestriction.Shear
public import BeyondBox.SphereRestriction.Incidence
public import BeyondBox.SphereBands.Jacobian
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Spherical Morse frames over a divisorial local ring
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Classical

namespace BeyondBox.SphereRestriction

open SphereBands

variable {R K : Type*} [CommRing R] [Field K] {n e f : ℕ}
variable {L : LocalFrame R K n}

/-- The row vector of pulled-back coordinate differentials. -/
def differential (L : LocalFrame R K n) (g : R) : Fin n → K :=
  fun j => L.ι (L.D j g)

lemma differential_mul (L : LocalFrame R K n) (u v : R) :
    differential L (u*v) = L.ι u • differential L v + L.ι v • differential L u := by
  ext j
  simp only [differential, L.mul, map_add, map_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Data of a regular top form at a prime on the resolution. The selected rows
correspond to one measurement per site, with a complementary row at each site.
The critical sites have product normal form with a parameter-dependent offset.
No Jacobian in difference or logarithmic coordinates is assumed. -/
structure MorseFrame (L : LocalFrame R K n) (e f : ℕ) where
  A : Matrix (Fin n) (Fin n) K
  jacUnit : Rˣ
  jacobian : A.det = L.ι (L.s ^ f * ↑jacUnit)
  sites : Finset (Fin n)
  anchor : Fin n
  mem : anchor ∈ sites
  mate : Equiv.Perm (Fin n)
  separate : ∀ i ∈ sites, mate i ∉ sites
  critical : Finset (Fin n)
  p : Fin n → R
  u : Fin n → R
  add : ∀ j x y, L.D j (x+y) = L.D j x + L.D j y
  regular : ∀ i ∈ sites, i ∉ critical → A i = differential L (p i)
  remaining : ∀ i ∉ sites, ∃ g, A i = differential L g
  uniformizer : Irreducible L.s
  product : ∀ i ∈ sites, i ∈ critical →
    ∃ (v h : R) (T : Finset (Fin n)) (w : Fin n → K),
      p i = h + u i * v ∧
      A i = differential L v ∧ A (mate i) = differential L (u i) ∧
      (∀ j ∈ T, j ∉ sites) ∧ mate i ∉ T ∧ differential L h = ∑ j ∈ T, w j • A j
  degree : ℕ
  raw : LocalIncidence degree L.s e sites anchor p

namespace MorseFrame

variable (M : MorseFrame L e f)

lemma incident (i : Fin n) (hi : i ∈ M.sites) (hne : i ≠ M.anchor) :
    ∃ g, M.p i - M.p M.anchor = L.s ^ e * g := M.raw.principal M.mem i hi hne

include M in
lemma differential_add (g h : R) : differential L (g+h) = differential L g + differential L h := by
  ext j
  simp only [differential, M.add, map_add, Pi.add_apply]

include M in
lemma differential_sub (g h : R) : differential L (g-h) = differential L g - differential L h := by
  apply eq_sub_iff_add_eq.mpr
  rw [← M.differential_add, sub_add_cancel]

/-- The pullback of either coordinate in a regular row cannot vanish
identically, since the regular volume form has nonzero Jacobian. -/
lemma coordinate_ne [IsDomain R] {i : Fin n} {g : R} (h : M.A i = differential L g) :
    g ≠ 0 := by
  intro hg
  have hdet : M.A.det = 0 := by
    apply det_eq_zero_of_row_eq_zero i
    intro j
    rw [h, hg]
    have hzero : differential L 0 = 0 := by
      have hs := M.differential_sub 0 0
      simpa only [sub_self] using hs
    exact congrFun hzero j
  rw [M.jacobian] at hdet
  exact (mul_ne_zero (pow_ne_zero _ L.nonzero) M.jacUnit.ne_zero)
    (L.inj (hdet.trans (map_zero L.ι).symm))

lemma coordinate_factor [IsDomain R] [IsDiscreteValuationRing R]
    {i : Fin n} {g : R} (h : M.A i = differential L g) :
    ∃ (a : ℕ) (ε : Rˣ), g = L.s ^ a * ↑ε := by
  obtain ⟨a, ε, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (M.coordinate_ne h) M.uniformizer
  exact ⟨a, ε, he.trans (mul_comm _ _)⟩

def factor (i : Fin n) : K := if i ∈ M.critical then L.ι (M.u i) else 1

lemma factor_ne [IsDomain R] (i : Fin n) (hi : i ∈ M.sites) : M.factor i ≠ 0 := by
  by_cases h : i ∈ M.critical
  · obtain ⟨_, _, _, _, _, _, hu, _⟩ := M.product i hi h
    rw [factor, ite_eq_left h]
    exact fun hzero => M.coordinate_ne hu (L.inj (hzero.trans (map_zero L.ι).symm))
  simp [factor, h]

/-- Switch from the first local coordinate to the measured value at every site. -/
def values : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun i => if i ∈ M.sites then differential L (M.p i) else M.A i)

lemma det_values : M.values.det = (∏ i ∈ M.sites, M.factor i) * M.A.det := by
  apply det_shear
  · intro j hj
    simp [matrix_row, values, hj]
  · intro i hi
    by_cases h : i ∈ M.critical
    · obtain ⟨v, g, T, w, hp, hv, hu, ht, hmate, hg⟩ := M.product i hi h
      refine ⟨insert (M.mate i) T, fun j => if j = M.mate i then L.ι v else w j,
        ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact M.separate _ hi
        · exact ht _ hj
      · have ht' : (∑ j ∈ T, (if j = M.mate i then L.ι v else w j) • M.A j) =
            ∑ j ∈ T, w j • M.A j := by
          refine sum_congr rfl fun j hj => ?_
          rw [ite_eq_right (show j ≠ M.mate i by rintro rfl; contradiction)]
        have hv' : M.values i = differential L (M.p i) := by simp [matrix_row, values, hi]
        rw [hv', hp, M.differential_add, differential_mul, hg, sum_insert hmate]
        simp only [ht', hv, hu, factor, ite_eq_left h]
        ac_rfl
    · refine ⟨∅, fun _ => 0, by simp, ?_⟩
      simp [matrix_row, values, hi, factor, h, M.regular i hi h]

end MorseFrame

end BeyondBox.SphereRestriction
