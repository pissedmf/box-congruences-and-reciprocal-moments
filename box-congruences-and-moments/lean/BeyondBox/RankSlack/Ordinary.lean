module

public import BeyondBox.TwistParameters.Grid
public import BeyondBox.GranvilleCount.Davenport

/-!
# Single residue classes in bounded real sectors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RankSlack

open BeyondBox.GranvilleCount BeyondBox.TwistParameters

theorem residue_mass (q : ℕ) : Plane.residueMass q = primitiveMass q / (q:ℝ)^2 := by
  rw [Plane.residueMass,primitiveMass,div_eq_mul_inv,← tsum_mul_right]
  refine tsum_congr fun d => ?_
  simp only [mob,sieveTerm,mul_pow]
  split
  · simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · simp

theorem ordinary {q : ℕ} [NeZero q] {r : Residue q} {D : Finset Plane.Pair} {V P C : ℝ}
    (h : PlaneLattice D V P C) (hV : |V| ≤ C*P^2)
    (hb : ∀ v ∈ D, v ≠ 0 ∧ (v.1.natAbs:ℝ) ≤ P ∧ (v.2.natAbs:ℝ) ≤ P)
    (hu : ∀ v, reduce q v = r → (content v).Coprime q) :
    Plane.Ordinary (D.filter fun v => reduce q v = r) q V P C := by
  refine ⟨NeZero.pos q,?_,?_,?_,hV,?_⟩
  · intro v hv
    have hn := (hb v (mem_filter.mp hv).1).1
    by_contra! he
    exact hn (Prod.ext (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero he.1))
      (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero he.2)))
  · exact fun v hv => (hb v (mem_filter.mp hv).1).2
  · exact fun v hv => hu v (mem_filter.mp hv).2
  · intro d hd _ hc
    obtain ⟨z,hz⟩ := crt_pair hc r
    have he : Plane.multiples (D.filter fun v => reduce q v = r) d =
        D.filter fun v => reduce (q*d) v = z := by
      ext v
      simp only [Plane.multiples,mem_filter,hz,content,Nat.dvd_gcd_iff,and_assoc]
    rw [he]
    simpa only [Nat.cast_mul] using h (q*d) (mul_pos (NeZero.pos q) hd) z

end BeyondBox.RankSlack
