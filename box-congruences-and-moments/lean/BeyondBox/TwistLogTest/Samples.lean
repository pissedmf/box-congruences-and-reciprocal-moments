module

public import BeyondBox.TwistLogTest.Data
public import Mathlib.Data.Rat.Squarefree

/-!
# Unique assignment of square divisors to a primitive vector
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest

lemma side_bounds {m : ℕ} (hm : 0 < m) (U : ℕ) :
    U ≤ side U m ∧ (side U m)^2 ≤ U^2*m ∧ U^2*m ≤ 4*(side U m)^2 := by
  have hsq := Nat.sqrt_pos.mpr hm
  have hle : m ≤ 4 * Nat.sqrt m ^ 2 := by
    have h1 : Nat.sqrt m + 1 ≤ 2 * Nat.sqrt m := by omega
    exact (Nat.lt_succ_sqrt' m).le.trans ((Nat.pow_le_pow_left h1 2).trans_eq (by ring))
  refine ⟨Nat.le_mul_of_pos_right U hsq, ?_, ?_⟩
  · rw [side, mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.sqrt_le' m)
  · exact (Nat.mul_le_mul_left (U^2) hle).trans_eq (by unfold side; ring)

lemma quartic_eval (s : Seed) : quartic (vector s) = 6 * modulus (factors s.2.1 s.2.2) := by
  simp only [quartic,vector,modulus,factors]
  rw [show 12*s.2.1 + 2*s.2.2 - s.2.2 = s.2.2 + 12*s.2.1 by omega]
  ring

theorem factor_twist {s : Seed} (hf : fits s.1 s.2.1 s.2.2) :
    quartic (vector s) = modulus s.1 ^ 2 * twist s := by
  obtain ⟨ha,hb,hc,hd⟩ := hf
  rw [quartic_eval]
  simp only [twist,modulus,quotients,factors]
  calc
    _ = 6 * ((s.1.1^2*(s.2.2/s.1.1^2)) *
          (s.1.2.1^2*((s.2.2+4*s.2.1)/s.1.2.1^2)) *
          (s.1.2.2.1^2*((s.2.2+6*s.2.1)/s.1.2.2.1^2)) *
          (s.1.2.2.2^2*((s.2.2+12*s.2.1)/s.1.2.2.2^2))) := by
          rw [Nat.mul_div_cancel' ha,Nat.mul_div_cancel' hb,
            Nat.mul_div_cancel' hc,Nat.mul_div_cancel' hd]
    _ = _ := by ring

lemma squarepart_unique {a b n : ℕ} (ha : 0 < a) (h1 : a^2 ∣ n) (h2 : b^2 ∣ n)
    (h3 : Squarefree (n/a^2)) (h4 : Squarefree (n/b^2)) : a = b := by
  have he := (Nat.mul_div_cancel' h1).trans (Nat.mul_div_cancel' h2).symm
  have hd : n / a^2 = n / b^2 := by
    have hq := Rat.sq_mul_squarefree_unique (Int.squarefree_natCast.mpr h3)
      (Int.squarefree_natCast.mpr h4) a b (by positivity) (by exact_mod_cast he)
    exact_mod_cast hq
  rw [← hd] at he
  exact (sq_eq_sq₀ (Nat.zero_le a) (Nat.zero_le b)).mp (mul_right_cancel₀ h3.ne_zero he)

lemma assigned_unique {v w : Quad} {u b : ℕ}
    (hpos : 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2.1 ∧ 0 < v.2.2.2)
    (hv : fits v u b) (hw : fits w u b)
    (hs : sf (quotients v u b)) (ht : sf (quotients w u b)) : v = w := by
  obtain ⟨h1,h2,h3,h4⟩ := hpos
  exact Prod.ext (squarepart_unique h1 hv.1 hw.1 hs.1 ht.1)
    (Prod.ext (squarepart_unique h2 hv.2.1 hw.2.1 hs.2.1 ht.2.1)
      (Prod.ext (squarepart_unique h3 hv.2.2.1 hw.2.2.1 hs.2.2.1 ht.2.2.1)
        (squarepart_unique h4 hv.2.2.2 hw.2.2.2 hs.2.2.2 ht.2.2.2)))

theorem vector_inj {W U Y : ℕ} : Set.InjOn vector ↑(samples W U Y) := by
  rintro ⟨v,u,b⟩ h ⟨v',u',b'⟩ h' he
  simp only [vector, Prod.mk.injEq] at he
  obtain ⟨h1,rfl⟩ := he
  have hu : u = u' := by omega
  subst u'
  obtain ⟨hv,hc⟩ := sample_mem h
  obtain ⟨_,hc'⟩ := sample_mem h'
  have hvv : v = v' := assigned_unique hv.factors_pos hc.assigned hc'.assigned
    hc.exact_parts hc'.exact_parts
  rw [hvv]

end BeyondBox.TwistLogTest
