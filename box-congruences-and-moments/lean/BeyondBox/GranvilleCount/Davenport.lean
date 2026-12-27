module

public import BeyondBox.GranvilleCount.Residues
public import BeyondBox.GranvilleCount.Sieve

/-!
# From single lattice classes to congruence counts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.GranvilleCount

/-- The one-dimensional specialization of the lattice estimate for a bounded
semialgebraic family, as in Barroero and Widmer, Theorem 1.3. -/
def LineLattice (D : Finset ℤ) (V C : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ z : ZMod d,
    |((D.filter (fun x : ℤ ↦ (x:ZMod d) = z)).card : ℝ) - V/d| ≤ C

/-- The corresponding planar specialization for a box of radius `P`.
This assumption concerns single translates, without any gcd condition. -/
def PlaneLattice (D : Finset Vector) (V P C : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ z : Residue d,
    |((D.filter (fun x ↦ reduce d x = z)).card : ℝ) - V/(d:ℝ)^2| ≤ C * (1 + P/d)

variable {q : ℕ} [NeZero q] {V C P : ℝ}

def lineMass (q : ℕ) [NeZero q] (rule : ℤ → Prop) : ℝ :=
  (classSet (fun x : ℤ ↦ (x : ZMod q)) rule).card / (q:ℝ)

theorem LineLattice.bound {D : Finset ℤ} {rule : ℤ → Prop}
    (h : LineLattice D V C) (hc : 0 ≤ C)
    (hr : ∀ x y : ℤ, (x:ZMod q) = y → (rule x ↔ rule y)) :
    |((D.filter rule).card : ℝ) - V * lineMass q rule| ≤ q*C := by
  let R := classSet (fun x : ℤ ↦ (x : ZMod q)) rule
  have he : ((D.filter rule).card : ℝ) =
      ∑ r ∈ R, ((D.filter (fun x : ℤ ↦ (x:ZMod q) = r)).card : ℝ) := by
    simp only [← sum_boole]
    rw [sum_comm (s := R)]
    exact sum_congr rfl (fun x _ ↦ by simp only [sum_ite_eq, show (x:ZMod q) ∈ R ↔ rule x
      from classSet_mem hr x])
  have hu : (R.card : ℝ) ≤ q := Nat.cast_le.mpr (by simpa [ZMod.card] using card_le_univ R)
  have hm : V * lineMass q rule = ∑ _ ∈ R, V/q := by
    rw [sum_const, nsmul_eq_mul]
    change V * (R.card / (q:ℝ)) = _
    ring
  rw [he, hm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ C
    (fun r _ ↦ h q (NeZero.pos q) r)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hu hc

def primitiveClasses (q : ℕ) [NeZero q] (rule : Vector → Prop) : Finset (Residue q) :=
  classSet (reduce q) (fun v ↦ rule v ∧ (content v).Coprime q)

def planeMass (q : ℕ) [NeZero q] (rule : Vector → Prop) : ℝ :=
  (primitiveClasses q rule).card / (q:ℝ)^2 * primitiveMass q

theorem primitiveClasses_mem {rule : Vector → Prop}
    (hr : ∀ x y, reduce q x = reduce q y → (rule x ↔ rule y)) (v : Vector) :
    reduce q v ∈ primitiveClasses q rule ↔ rule v ∧ (content v).Coprime q := by
  refine classSet_mem (fun x y he ↦ and_congr (hr x y he) ?_) v
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, content_congr he]

theorem PlaneLattice.bound {D : Finset Vector} {rule : Vector → Prop}
    (h : PlaneLattice D V P C) (hC : 0 ≤ C) (hP : 1 ≤ P)
    (hV : 0 ≤ V) (hV' : V ≤ 4*P^2)
    (hD : ∀ v ∈ D, v ≠ 0 ∧ (v.1.natAbs:ℝ) ≤ P ∧ (v.2.natAbs:ℝ) ≤ P)
    (hr : ∀ x y, reduce q x = reduce q y → (rule x ↔ rule y)) :
    |((D.filter fun v ↦ rule v ∧ content v = 1).card : ℝ) - V * planeMass q rule| ≤
      (q:ℝ)^2 * (C * P * (2 + Real.log P)) + 8 * P := by
  let R := primitiveClasses q rule
  let s := D.filter (fun v ↦ reduce q v ∈ R)
  have hb (x : Vector) (hx : x ∈ s) : 0 < content x ∧ (content x:ℝ) ≤ P := by
    obtain ⟨ho,hx',hy'⟩ := hD x (mem_filter.mp hx).1
    exact content_bounds ho hx' hy'
  have hclasses : Classes s content (reduce q) R q P := by
    refine ⟨fun _ hx ↦ (mem_filter.mp hx).2, fun x hx ↦ (hb x hx).1,
      fun x hx ↦ (hb x hx).2, fun x hx ↦ ?_, ?_⟩
    · exact ((primitiveClasses_mem hr x).mp (mem_filter.mp hx).2).2
    · have hu : R.card ≤ q*q := by
        simpa only [Residue, Fintype.card_prod, ZMod.card] using card_le_univ R
      rw [sq]
      exact_mod_cast hu
  have he : D.filter (fun x ↦ rule x ∧ content x = 1) = s.filter (fun x ↦ content x = 1) := by
    ext x
    by_cases hx : content x = 1 <;>
      simp [s, R, primitiveClasses_mem hr, hx]
  rw [he]
  refine hclasses.bound hP hC hV hV' ?_
  intro r hr' l hl hc
  obtain ⟨z,hz⟩ := crt_pair hc r
  have hh : classCount s content (reduce q) r l =
      ((D.filter (fun x ↦ reduce (q*l) x = z)).card : ℝ) := by
    unfold classCount
    congr 2
    ext x
    simp only [s, mem_filter, hz]
    by_cases he : reduce q x = r <;> simp [he, hr']
  have hl' := (mem_below.mp hl).1
  have hd := h (q*l) (mul_pos (NeZero.pos q) hl') z
  rw [Nat.cast_mul, mul_pow, ← div_div] at hd
  rw [hh]
  refine hd.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC)
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (zero_le_one.trans hP) (by positivity)
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast NeZero.pos q))

end BeyondBox.GranvilleCount
