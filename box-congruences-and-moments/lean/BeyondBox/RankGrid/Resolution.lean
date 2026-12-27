module

public import BeyondBox.RankGrid.Haar
public import BeyondBox.RankStrata.Main

/-!
# Finite-place resolution, refinement and exact stratum mass
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter MeasureTheory BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.RankGrid

open scoped ENNReal

/-- The first power of p resolving scale L. -/
theorem level_exists {p : ℕ} (hp : 1 < p) (L : ℝ) :
    ∃ j : ℕ, L ≤ (p:ℝ)^j :=
  ((tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp : 1 < (p:ℝ))).eventually
    (eventually_ge_atTop L)).exists

def level (p : ℕ) (L : ℝ) :=
  if h : 1 < p then Nat.find (level_exists h L) else 0

theorem level_bounds {p : ℕ} {L : ℝ} (hp : 1 < p) (hL : 1 ≤ L) :
    L ≤ (p:ℝ)^level p L ∧ (p:ℝ)^level p L ≤ p * L := by
  have hx : 1 < (p:ℝ) := by exact_mod_cast hp
  rw [level,dite_eq_left hp]
  refine ⟨Nat.find_spec (level_exists hp L),?_⟩
  generalize he : Nat.find (level_exists hp L) = i
  cases i with
  | zero => rw [pow_zero]; exact one_le_mul_of_one_le_of_one_le hx.le hL
  | succ i =>
    have hi : i < Nat.find (level_exists hp L) := by omega
    have h : (p:ℝ)^i < L := lt_of_not_ge (Nat.find_min (level_exists hp L) hi)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left h.le (by positivity)

def localMod (S : Finset ℕ) (L : ℝ) := ∏ p ∈ S, p^level p L

theorem localMod_bounds {S : Finset ℕ} (hp : ∀ p ∈ S, 1 < p) {L : ℝ} (hL : 1 ≤ L) :
    0 < localMod S L ∧
    (localMod S L:ℝ) ≤ (∏ p ∈ S, (p:ℝ)) * L^(S.card:ℝ) := by
  unfold localMod
  constructor
  · exact prod_pos fun p h => pow_pos (zero_lt_one.trans (hp p h)) _
  rw [Nat.cast_prod, Real.rpow_natCast, ← prod_const, ← prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p h => by
    rw [Nat.cast_pow]
    exact (level_bounds (hp p h) hL).2

variable {m q : ℕ}

def repr {q : ℕ} (r : Residue q) : Vector := ((r.1.val:ℤ),(r.2.val:ℤ))

theorem drop [NeZero q] (h : m ∣ q) {x : Vector} {r : Residue q} (he : reduce q x = r) :
    reduce m (repr r) = reduce m x := by
  have hh : reduce q (repr r) = reduce q x := by
    rw [he]
    simp [reduce,repr]
  have hi (a b : ℤ) (hab : (a:ZMod q) = b) : (a:ZMod m) = b :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr
      (((ZMod.intCast_eq_intCast_iff _ _ _).mp hab).of_dvd (by exact_mod_cast h))
  exact Prod.ext (hi _ _ (congrArg Prod.fst hh)) (hi _ _ (congrArg Prod.snd hh))

namespace Local

variable {U : Type} [MeasurableSpace U] {ν : Measure U} (R : Local ν)
  {f : ℤ[X]} {n k : ℕ}

theorem refine_code [NeZero q] (h : m ∣ q) {u : U} {r : Residue q} (he : R.code q u = r) :
    reduce m (repr r) = R.code m u :=
  (drop h (show reduce q (R.lift q u) = r from he)).trans
    (R.compatible _ _ (NeZero.pos _) h u)

variable [IsFiniteMeasure ν]

def stratum (f : ℤ[X]) (n t : ℕ) := (R.profile f n).restrict t

def mass (f : ℤ[X]) (n : ℕ) (q : ℕ) (r : Residue q) (t : ℕ) :=
  (R.stratum f n t).real (R.cyl q r)

/-- Exact strata exhaust every admissible cylinder, including at bad primes. -/
theorem mass_sum [NeZero q] {r : Residue q}
    (hd : f.natDegree ≤ n) (hd' : n ≤ f.natDegree + 1) (h : ComplexSimple f)
    (hr : r ∈ primitiveClasses q (rule .all (formZ f n) m k)) :
    HasSum (R.mass f n q r) (TwistParameters.Plane.residueMass q) := by
  have hu := (R.profile f n).sum_restrict hd hd' h 1
  simp only [(R.profile f n).one,Measure.restrict_univ,one_dvd,ite_true] at hu
  have he : ν (R.cyl q r) = ∑' t, (R.stratum f n t) (R.cyl q r) := by
    have hmeas : MeasurableSet (R.cyl q r) := R.meas q (NeZero.pos _) r
    rw [← Measure.sum_apply (R.stratum f n) hmeas]
    exact congrArg (fun μ : Measure U => μ (R.cyl q r)) hu
  have ht : (∑' t, (R.stratum f n t) (R.cyl q r)) ≠ ∞ := he ▸ measure_ne_top ν _
  have hs := ENNReal.hasSum_toReal ht
  rw [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top ht), ← he] at hs
  rw [RankSlack.residue_mass, ← R.cyl_mass hr]
  exact hs

end Local

end BeyondBox.RankGrid
