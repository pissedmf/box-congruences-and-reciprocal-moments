module

public import BeyondBox.BranchFactors.Discs
public import BeyondBox.BranchFactors.Residues

/-!
# Depth tail on a primitive p-adic chart
-/

@[expose] public section

noncomputable section

section

open Finset MeasureTheory Polynomial
open scoped Classical

namespace BeyondBox.BranchFactors

variable {p : ℕ} [hp : Fact p.Prime]

/-- The two standard charts on the primitive p-adic vectors. -/
def vector (vertical : Bool) (u : ℤ_[p]ˣ) (t : ℤ_[p]) : ℤ_[p] × ℤ_[p] :=
  if vertical then (t*(u:ℤ_[p]),u) else (u,t*(u:ℤ_[p]))

def tube (P : Polynomial ℤ_[p]) (vertical : Bool) (k : ℕ) :=
  {v : ℤ_[p] × ℤ_[p] | ∃ (u : ℤ_[p]ˣ) (t : ℤ_[p]),
    v = vector vertical u t ∧ ‖P.eval t‖ ≤ radius p k}

theorem member_line {t x : ℤ_[p]} (vertical : Bool) (u : ℤ_[p]ˣ) {n : ℕ}
    (h : ‖t-x‖ ≤ radius p n) :
    reducePair p n (vector vertical u t) ∈
      unitLine ((PadicInt.toZModPow n) x) vertical := by
  let π : ℤ_[p] →+* ZMod (p^n) := PadicInt.toZModPow n
  let y := Units.map π.toMonoidHom u
  have hy : (y:ZMod (p^n)) = π (u:ℤ_[p]) := rfl
  have hx : π t = π x := (residue_eq n t x).mpr h
  apply mem_image.mpr
  refine ⟨y,mem_univ _,?_⟩
  change _ = (π (vector vertical u t).1,π (vector vertical u t).2)
  cases vertical <;> simp [vector,hy,map_mul,hx] <;> rfl

omit hp in
theorem radius_real (n : ℕ) : radius p n = (p:ℝ)^(-(n:ℝ)) := by
  unfold radius
  rw [← Real.rpow_intCast,Int.cast_neg,Int.cast_natCast]

variable [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure (ℤ_[p] × ℤ_[p])) [IsProbabilityMeasure μ] [Measure.IsAddLeftInvariant μ]

theorem tube_mass {P : Polynomial ℤ_[p]} (hs : SimpleChart P) (vertical : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, μ.real (tube P vertical k) ≤ C * radius p k := by
  obtain ⟨d,S,hS⟩ := hs.finite_cover
  have hd := radius_pos (p := p) d
  refine ⟨(1+S.card)/radius p d,by positivity,?_⟩
  intro k
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  rcases le_or_gt k d with h|h
  · have ht : μ.real (tube P vertical k) ≤ 1 := by
      simp
    exact mul_le_mul (ht.trans (le_add_of_nonneg_right (by positivity)))
      (radius_mono h) hd.le (by positivity)
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, k = n+1+d := ⟨k-d-1,by omega⟩
  let U := fun x : ℤ_[p] => reducePair p (n+1) ⁻¹'
    (unitLine ((PadicInt.toZModPow (n+1)) x) vertical : Set _)
  have ht : tube P vertical (n+1+d) ⊆ ⋃ x ∈ S, U x := by
    rintro _ ⟨u,t,rfl,ht⟩
    obtain ⟨x,hx,he⟩ := hS (n+1) t ht
    exact Set.mem_iUnion₂.mpr ⟨x,hx,member_line vertical u he⟩
  have hu : ∀ x, μ.real (U x) ≤ radius p (n+1) := by
    intro x
    unfold U
    rw [projective_mass,atLeast,radius_real]
    exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))
  rw [radius_add (p := p) (n+1) d,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hd.le
  refine ((measureReal_mono ht (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le S U)).trans ?_
  refine (sum_le_sum (s := S) (fun x _ => hu x)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (radius_pos _).le

theorem primitive_depth_mass {P Q : Polynomial ℤ_[p]} (hp : SimpleChart P)
    (hq : SimpleChart Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, μ.real (tube P false k ∪ tube Q true k) ≤
      C * (p:ℝ)^(-(k:ℝ)) := by
  obtain ⟨A,ha,hA⟩ := tube_mass μ hp false
  obtain ⟨B,hb,hB⟩ := tube_mass μ hq true
  refine ⟨A+B,by positivity,fun k => ?_⟩
  rw [← radius_real,add_mul]
  exact (measureReal_union_le _ _).trans (add_le_add (hA k) (hB k))

end BeyondBox.BranchFactors

end

/-!
## The zero locus and the uniform depth tail for a primitive binary form
-/

section

open Finset Filter Real MeasureTheory Polynomial
open scoped Classical

namespace BeyondBox.BranchFactors

variable {p : ℕ} [hp : Fact p.Prime]

/-- Two affine polynomials of the reduced branch form. The scaling factor
from a unit coordinate has norm one. -/
structure LocalForm (p : ℕ) [Fact p.Prime] where
  F : ℤ_[p] × ℤ_[p] → ℤ_[p]
  P : Bool → Polynomial ℤ_[p]
  simple : ∀ v, SimpleChart (P v)
  unit_norm : ∀ v u t, ‖F (vector v u t)‖ = ‖(P v).eval t‖

namespace LocalForm

variable (A : LocalForm p)

def depth (k : ℕ) :=
  {v : ℤ_[p] × ℤ_[p] | (IsUnit v.1 ∨ IsUnit v.2) ∧ ‖A.F v‖ ≤ radius p k}

theorem depth_cover (k : ℕ) :
    A.depth k ⊆ tube (A.P false) false k ∪ tube (A.P true) true k := by
  rintro ⟨x,y⟩ ⟨hx,ht⟩
  change IsUnit x ∨ IsUnit y at hx
  rcases hx with ⟨u,rfl⟩|⟨u,rfl⟩
  · let t := y * (↑(u⁻¹):ℤ_[p])
    have he : ((u:ℤ_[p]),y) = vector false u t := by simp [vector,t,mul_assoc]
    exact Or.inl ⟨u,t,he,by rw [← A.unit_norm,← he]; exact ht⟩
  · let t := x * (↑(u⁻¹):ℤ_[p])
    have he : (x,(u:ℤ_[p])) = vector true u t := by simp [vector,t,mul_assoc]
    exact Or.inr ⟨u,t,he,by rw [← A.unit_norm,← he]; exact ht⟩

variable [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure (ℤ_[p] × ℤ_[p])) [IsProbabilityMeasure μ] [Measure.IsAddLeftInvariant μ]

theorem mass :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, μ.real (A.depth k) ≤ C * (p:ℝ)^(-(k:ℝ)) := by
  obtain ⟨C,hc,h⟩ := primitive_depth_mass μ (A.simple false) (A.simple true)
  exact ⟨C,hc,fun k => (measureReal_mono (A.depth_cover k) (measure_ne_top μ _)).trans (h k)⟩

theorem zero_locus :
    μ {v : ℤ_[p] × ℤ_[p] | (IsUnit v.1 ∨ IsUnit v.2) ∧ A.F v = 0} = 0 := by
  let Z := {v : ℤ_[p] × ℤ_[p] | (IsUnit v.1 ∨ IsUnit v.2) ∧ A.F v = 0}
  obtain ⟨C,hc,h⟩ := A.mass μ
  apply (measureReal_eq_zero_iff (μ := μ) (s := Z)).mp
  refine le_antisymm (le_of_not_gt ?_) measureReal_nonneg
  intro hz
  obtain ⟨k,hk⟩ := PadicInt.exists_pow_neg_lt p (div_pos hz hc)
  have he : C * radius p k < μ.real Z := by
    rw [mul_comm]
    exact (lt_div_iff₀ hc).mp hk
  have hZ : Z ⊆ A.depth k := by
    rintro z ⟨h₁,h₂⟩
    exact ⟨h₁,by rw [h₂,norm_zero]; exact (radius_pos _).le⟩
  rw [radius_real] at he
  exact not_le.mpr he ((measureReal_mono hZ (measure_ne_top μ _)).trans (h k))

end LocalForm

/-- The local constants at the finitely many exceptional primes can be
absorbed into a single uniform constant. -/
theorem uniform_depth {M : Nat.Primes → ℕ → ℝ} {C : ℝ}
    (hC : 0 < C) (fixed : ∀ p : Nat.Primes, ∃ B : ℝ, 0 < B ∧
      ∀ k : ℕ, M p k ≤ B * (p.val:ℝ)^(-(k:ℝ)))
    (good : ∀ᶠ p : Nat.Primes in cofinite, ∀ k : ℕ, M p k ≤ C * (p.val:ℝ)^(-(k:ℝ))) :
    ∃ D : ℝ, 0 < D ∧ ∀ (p : Nat.Primes) (k : ℕ), M p k ≤ D * (p.val:ℝ)^(-(k:ℝ)) := by
  choose B hB h using fixed
  let S := (Filter.eventually_cofinite.mp good).toFinset
  have hs : 0 ≤ ∑ p ∈ S, B p := sum_nonneg fun p _ => (hB p).le
  refine ⟨C + ∑ p ∈ S, B p,by positivity,?_⟩
  intro p k
  by_cases hp : p ∈ S
  · exact (h p k).trans (mul_le_mul_of_nonneg_right
      ((single_le_sum (f := B) (fun q _ => (hB q).le) hp).trans
        (le_add_of_nonneg_left hC.le)) (by positivity))
  · have ht : ∀ k : ℕ, M p k ≤ C * (p.val:ℝ)^(-(k:ℝ)) := by
      by_contra he
      exact hp ((Filter.eventually_cofinite.mp good).mem_toFinset.mpr he)
    exact (ht k).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs) (by positivity))

end BeyondBox.BranchFactors

end
