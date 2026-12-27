module

public import BeyondBox.RankStrata.Inversion

/-!
# Positive masses for binary forms with simple roots
-/

@[expose] public section

noncomputable section

open Polynomial BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.RankStrata


variable {f : ℤ[X]} {n : ℕ}

theorem positive_baseline (hd : f.natDegree ≤ n) (hd' : n ≤ f.natDegree + 1)
    (h : ComplexSimple f) : 0 < planeDensity .all f n 1 1 := by
  rw [(plane_local f n).eq (plane_law hd hd' h) (plane_base f n)]
  simpa [law] using primitiveMass_pos 1

/-- Divisibility probabilities give the upper bound at every exact value,
even when small primes force the first several masses to vanish. -/
def ofDistribution (hd : f.natDegree ≤ n) (hd' : n ≤ f.natDegree + 1) (h : ComplexSimple f)
    (M : ℕ → ℝ) (zero : M 0 = 0) (nonneg : ∀ t, 0 ≤ M t)
    (dist : ∀ m k : ℕ, m*k ≠ 0 →
      HasSum (fun t => if m*k ∣ t then M t else 0) (planeDensity .all f n m k)) :
    Mass f n :=
  let pc := (plane_density hd hd' h).decay (1/16) (by norm_num)
  { mass := M
    cap := pc.choose
    cap_pos := pc.choose_spec.1
    zero := zero
    nonneg := nonneg
    support := by
      by_contra! hz
      have hm (t : ℕ) : M t = 0 := le_antisymm (hz t) (nonneg t)
      have hs := (dist 1 1 (by norm_num)).tsum_eq
      simp only [hm, ite_self, tsum_zero] at hs
      exact (positive_baseline hd hd' h).ne hs
    density := by
      intro t ht
      have hs := dist t 1 (by simpa using ht.ne')
      have hb := hs.summable.le_tsum t (fun u _ => by split; exact nonneg u; exact le_rfl)
      rw [hs.tsum_eq, mul_one, ite_eq_left (dvd_refl _)] at hb
      refine hb.trans ?_
      simpa only [mul_one, show (-2+(1:ℝ)/16) = -31/16 by norm_num] using
        pc.choose_spec.2 t 1 (by simpa using ht)
    distribution := dist }

/-- Construct the masses directly by absolutely convergent inversion,
without any profinite measure as an additional hypothesis. -/
def make (hd : f.natDegree ≤ n) (hd' : n ≤ f.natDegree + 1) (h : ComplexSimple f) :
    Mass f n := by
  let A := planeA f n
  have hA := plane_law hd hd' h
  have hb : HasProd (fun p : Nat.Primes => A p 0) (primitiveMass 1) :=
    all_primes_product.congr_fun (fun p => plane_base f n p p.property)
  have hB := primitiveMass_pos 1
  have hz : sigma (law A (primitiveMass 1)) 0 = 0 := by simp [sigma, law]
  refine ofDistribution hd hd' h (sigma (law A (primitiveMass 1))) hz ?_ ?_
  · intro t
    rcases Nat.eq_zero_or_pos t with ht|ht
    · rw [ht,hz]
    exact hA.sigma_nonneg hB hb ht
  · intro m k hmk
    rw [(plane_local f n).eq hA (plane_base f n)]
    exact multiples hA hB hmk

end BeyondBox.RankStrata
