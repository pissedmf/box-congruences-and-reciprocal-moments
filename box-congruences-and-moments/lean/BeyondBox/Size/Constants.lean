module

public import BeyondBox.Size.Relation

/-!
# Rational combinations cost no powers of the Laurent variable
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {ι : Type} {K : Type} [Field K] {b c t v : ℝ} {r W : ℕ}

variable {U : Stream ι}

variable {V : Window U} {a : ℕ}

namespace Window

variable (V)

theorem nat (n : ℕ) : V.Short 0 n := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact V.zero _
  | succ i ih => rw [Nat.cast_succ]; exact ih.add V.one

theorem int (n : ℤ) : V.Short 0 n := by
  cases n with
  | ofNat i => rw [Int.ofNat_eq_natCast,Int.cast_natCast]; exact V.nat i
  | negSucc i => rw [Int.cast_negSucc]; exact (V.nat _).neg

theorem inverse (hg : U.Growing) (n : ℕ) (hn : 0 < n) :
    V.Short 0 (n:U.Limit)⁻¹ := by
  have hu : ∀ᶠ i in U.l, (U.D i).Exact (n:U.F i) 0 := by
    filter_upwards [hg n hn] with i hi
    simpa using ((U.D i).unit_iff (n:(U.D i).ring)).mp (by simpa using hi)
  let z : U.Ring := ⟨fun i => (n:U.F i)⁻¹, fun _ ht => hu.mono fun i hi => by
    have he := hi.high_inv
    rw [neg_zero] at he
    exact (U.D i).lower he ht.le⟩
  have hv (i) : U.read i z = (n:U.F i)⁻¹ := rfl
  refine ⟨z,eq_inv_of_mul_eq_one_left ?_,Eventually.of_forall ?_⟩
  · rw [← map_natCast U.take n,← map_mul,← map_one U.take,U.eq]
    refine ⟨1,one_pos,?_⟩
    filter_upwards [hu] with i hi
    rw [map_mul,hv,map_natCast,inv_mul_cancel₀ hi.nz,map_one,sub_self]
    exact (U.D i).zero _
  intro i
  rw [hv]
  have hm : (n:U.F i)⁻¹ ∈ V.A i := (V.A i).inv_mem (natCast_mem (V.A i) n)
  have h := (V.S 0 i).smul_mem (⟨_,hm⟩ : V.A i) (Size.one (V.A i) (V.z i) _ _ 0)
  change (n:U.F i)⁻¹ * 1 ∈ _ at h
  rwa [mul_one] at h

theorem rat (hg : U.Growing) (q : ℚ) : V.Short 0 q := by
  rw [Rat.cast_def (K := U.Limit) q,div_eq_mul_inv]
  have he := (V.int q.num).mul (V.inverse hg q.den q.den_pos)
  rw [zero_add] at he
  exact he

end Window

end BeyondBox.Size
