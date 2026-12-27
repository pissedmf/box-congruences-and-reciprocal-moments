module

public import BeyondBox.RankStrata.Profile
public import BeyondBox.RankSlack.Form
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Square divisibility on primitive profinite pairs
-/

@[expose] public section

noncomputable section

open Finset Polynomial MeasureTheory BeyondBox.GranvilleCount BeyondBox.GranvilleTwists
open scoped Classical

namespace BeyondBox.RankGrid

/-- Fixed unrenormalized product Haar cylinder law, independent of the form. -/
structure Local {U : Type} [MeasurableSpace U] (ν : Measure U) where
  lift : ℕ → U → Vector
  compatible : ∀ m q, 0 < q → m ∣ q → ∀ u, reduce m (lift q u) = reduce m (lift m u)
  primitive : ∀ q, 0 < q → ∀ u, (content (lift q u)).Coprime q
  meas : ∀ q, 0 < q → ∀ r : Residue q, MeasurableSet {u | reduce q (lift q u) = r}
  haar : ∀ q, 0 < q → ∀ v : Vector, (content v).Coprime q →
    ν.real {u | reduce q (lift q u) = reduce q v} =
      (∏' p : Nat.Primes, if (p:ℕ) ∣ q then (1:ℝ) else 1-1/((p:ℕ):ℝ)^2) / (q:ℝ)^2

variable {U : Type} [MeasurableSpace U] {ν : Measure U} {f : ℤ[X]} {n m k q : ℕ}

theorem class_iff [NeZero q] (h : (m*k)^2 ∣ q) (v : Vector) :
    reduce q v ∈ primitiveClasses q (rule .all (formZ f n) m k) ↔
      ((m*k:ℕ):ℤ)^2 ∣ formZ f n v ∧ (content v).Coprime q := by
  have he (x y : Vector) (hx : reduce q x = reduce q y) :
      rule .all (formZ f n) m k x ↔ rule .all (formZ f n) m k y := by
    have hm := (form_congr f n q hx).of_dvd
      (show ((m*k:ℕ):ℤ)^2 ∣ (q:ℤ) by exact_mod_cast h)
    simp only [rule, Part.test,true_and,← Int.modEq_zero_iff_dvd]
    exact ⟨hm.symm.trans,hm.trans⟩
  simpa only [rule, Part.test, true_and] using primitiveClasses_mem he v

theorem class_card [NeZero q] (f : ℤ[X]) (n m k : ℕ) :
    ((primitiveClasses q (rule .all (formZ f n) m k)).card:ℝ) ≤ (q:ℝ)^2 := by
  have h := card_le_univ (primitiveClasses q (rule .all (formZ f n) m k))
  rw [Fintype.card_prod,ZMod.card,← sq] at h
  exact_mod_cast h

namespace Local

variable (R : Local ν)

def code (q : ℕ) (u : U) := reduce q (R.lift q u)
def cyl (q : ℕ) (r : Residue q) : Set U := {u | R.code q u = r}

theorem cyl_mass [NeZero q] {r : Residue q}
    (hr : r ∈ primitiveClasses q (rule .all (formZ f n) m k)) :
    ν.real (R.cyl q r) = primitiveMass q / (q:ℝ)^2 := by
  obtain ⟨_,v,rfl,_,hv⟩ := mem_filter.mp hr
  exact (R.haar _ (NeZero.pos _) v hv).trans
    (congrArg (fun y : ℝ => y / (q:ℝ)^2) (primitiveMass_product q).tprod_eq)

def test (f : ℤ[X]) (n d : ℕ) : Set U :=
  {u | 0 < d ∧ (d:ℤ)^2 ∣ formZ f n (R.lift (d^2) u)}

theorem test_at {d : ℕ} (hd : 0 < d) (hq : 0 < q) (h : d^2 ∣ q) (u : U) :
    u ∈ R.test f n d ↔ (d:ℤ)^2 ∣ formZ f n (R.lift q u) := by
  have he := form_congr f n _ (R.compatible _ _ hq h u)
  rw [Nat.cast_pow] at he
  simp only [test,Set.mem_ofPred_eq,and_iff_right hd,← Int.modEq_zero_iff_dvd]
  exact ⟨he.trans,he.symm.trans⟩

theorem test_class [NeZero q] (hp : 0 < m*k) (h : (m*k)^2 ∣ q) (u : U) :
    u ∈ R.test f n (m*k) ↔
      R.code q u ∈ primitiveClasses q (rule .all (formZ f n) m k) := by
  have hq := NeZero.pos q
  rw [R.test_at hp hq h,code,class_iff h,and_iff_left (R.primitive q hq u)]

theorem test_union [NeZero q] (hp : 0 < m*k) (h : (m*k)^2 ∣ q) :
    R.test f n (m*k) =
      ⋃ r ∈ primitiveClasses q (rule .all (formZ f n) m k), R.cyl q r := by
  ext u
  simp only [R.test_class hp h,Set.mem_iUnion,cyl,Set.mem_ofPred_eq]
  exact ⟨fun hu => ⟨_,hu,rfl⟩,fun ⟨_,hr,he⟩ => he.symm ▸ hr⟩

theorem square_mass [IsFiniteMeasure ν] (f : ℤ[X]) (n m k : ℕ) (hp : m*k ≠ 0) :
    ν.real (R.test f n (m*k)) = planeDensity .all f n m k := by
  let q := modulus m k
  let : NeZero q := modulus_nonzero hp
  have h : (m*k)^2 ∣ q := dvd_mul_left _ _
  let I := primitiveClasses q (rule .all (formZ f n) m k)
  have hd : Set.PairwiseDisjoint (I : Set (Residue q)) (R.cyl q) := by
    intro i _ j _ hne
    exact Set.disjoint_left.mpr fun u hu hv =>
      hne ((show R.code q u = i from hu).symm.trans hv)
  rw [R.test_union (Nat.pos_of_ne_zero hp) h,measureReal_biUnion_finset hd
    (fun r _ => R.meas q (NeZero.pos _) r), planeDensity_eq hp,planeMass]
  rw [sum_congr rfl (fun _ hr => R.cyl_mass hr),sum_const,nsmul_eq_mul]
  unfold q
  ring

theorem test_measurable (f : ℤ[X]) (n d : ℕ) : MeasurableSet (R.test f n d) := by
  by_cases h : d = 0
  · simp [h,test]
  have hp : 0 < d*1 := by omega
  let : NeZero ((d*1)^2) := ⟨by positivity⟩
  rw [← mul_one d,R.test_union hp (dvd_refl _)]
  exact MeasurableSet.biUnion (countable_toSet _) fun r _ => R.meas _ (NeZero.pos _) r

theorem test_mono (f : ℤ[X]) (n d k : ℕ) (h : d ∣ k) : R.test f n k ⊆ R.test f n d := by
  intro u hu
  have hp := Nat.pos_of_dvd_of_pos h hu.1
  rw [R.test_at hp (pow_pos hu.1 2) (pow_dvd_pow_of_dvd h 2)]
  exact dvd_trans (pow_dvd_pow_of_dvd (by exact_mod_cast h : (d:ℤ) ∣ k) 2) hu.2

theorem test_join (f : ℤ[X]) (n d k : ℕ) :
    R.test f n d ∩ R.test f n k ⊆ R.test f n (d.lcm k) := by
  intro u hu
  have hp := Nat.lcm_pos hu.1.1 hu.2.1
  have hq := pow_pos hp 2
  have hd := (R.test_at hu.1.1 hq (pow_dvd_pow_of_dvd (Nat.dvd_lcm_left _ _) 2) u).mp hu.1
  have hk := (R.test_at hu.2.1 hq (pow_dvd_pow_of_dvd (Nat.dvd_lcm_right _ _) 2) u).mp hu.2
  refine ⟨hp,?_⟩
  by_cases he : formZ f n (R.lift (d.lcm k ^ 2) u) = 0
  · rw [he]
    exact dvd_zero _
  rw [sq_dvd_iff he] at hd hk ⊢
  exact Nat.lcm_dvd hd hk

/-- All arithmetic tests, before taking exact square-part strata. -/
def profile [IsFiniteMeasure ν] (f : ℤ[X]) (n : ℕ) : RankStrata.Profile U f n ν where
  test := R.test f n
  measurable := R.test_measurable f n
  zero := by simp [test]
  one := by ext; simp [test]
  mono := R.test_mono f n
  join := R.test_join f n
  mass := R.square_mass f n

end Local

end BeyondBox.RankGrid
