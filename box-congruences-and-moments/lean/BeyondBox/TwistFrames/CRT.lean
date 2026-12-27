module

public import BeyondBox.TwistFrames.Reduction

/-!
# Chinese remaindering of the projective root labels
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

variable {A B : ℤ} {m n u : ℕ} {r s : Root}

theorem down_trans (hn : n ∣ m) (hm : m ∣ u) (hr : IsRoot A B u r) :
    down n (down m r) = down n r := by
  have he : n.gcd (m.gcd r.1) = n.gcd r.1 := by rw [← Nat.gcd_assoc,Nat.gcd_eq_left hn]
  have hd : (n / n.gcd r.1)^2 ∣ (m / m.gcd r.1)^2 := by
    rw [down_index (hn.trans hm) hr,down_index hm hr]
    exact pow_dvd_pow_of_dvd (Nat.gcd_dvd_gcd_of_dvd_left _ hn) 2
  simp only [down, he,Nat.mod_mod_of_dvd _ hd]

private theorem first_prod (hc : m.Coprime n) (hd : u ∣ m*n) :
    m.gcd u * n.gcd u = u := by
  rw [Nat.gcd_comm m, Nat.gcd_comm n, ← hc.gcd_mul, Nat.gcd_eq_left hd]

private theorem index_prod (hc : m.Coprime n) (hr : IsRoot A B (m*n) r) :
    m / m.gcd r.1 * (n / n.gcd r.1) = m*n / r.1 := by
  rw [down_index (dvd_mul_right _ _) hr,down_index (dvd_mul_left _ _) hr]
  exact first_prod hc (Nat.div_dvd_of_dvd hr.2.1)

theorem down_injective (hc : m.Coprime n) (hr : IsRoot A B (m*n) r)
    (hs : IsRoot A B (m*n) s) (hm : down m r = down m s) (hn : down n r = down n s) :
    r = s := by
  have h1 : m.gcd r.1 = m.gcd s.1 := congrArg Prod.fst hm
  have h2 : n.gcd r.1 = n.gcd s.1 := congrArg Prod.fst hn
  have he : r.1 = s.1 := by
    rw [← first_prod hc hr.2.1, h1,h2,first_prod hc hs.2.1]
  apply Prod.ext he
  have ha := hr.2.2.2.1
  rw [he] at ha
  have hmc : r.2 ≡ s.2 [MOD (m / m.gcd s.1)^2] := by
    simpa only [down,he, Nat.ModEq] using congrArg Prod.snd hm
  have hnc : r.2 ≡ s.2 [MOD (n / n.gcd s.1)^2] := by
    simpa only [down,he,Nat.ModEq] using congrArg Prod.snd hn
  have hp := Nat.Coprime.of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m s.1))
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n s.1)) hc
  have h := (Nat.modEq_and_modEq_iff_modEq_mul (hp.pow 2 2)).mp ⟨hmc,hnc⟩
  rw [← mul_pow,index_prod hc hs] at h
  exact h.eq_of_lt_of_lt ha hs.2.2.2.1

theorem down_surjective (hc : m.Coprime n) (hr : IsRoot A B m r) (hs : IsRoot A B n s) :
    ∃ t, IsRoot A B (m*n) t ∧ down m t = r ∧ down n t = s := by
  let g := m/r.1
  let f := n/s.1
  have hd : g ∣ m := Nat.div_dvd_of_dvd hr.2.1
  have he : f ∣ n := Nat.div_dvd_of_dvd hs.2.1
  have hq := Nat.Coprime.of_dvd hd he hc
  let t := Nat.chineseRemainder (hq.pow 2 2) r.2 s.2
  have hlt : t.val < g^2 * f^2 :=
    Nat.chineseRemainder_lt_mul _ _ _ (pow_ne_zero _ (index_pos hr).ne')
      (pow_ne_zero _ (index_pos hs).ne')
  have hmf : m.gcd (r.1*s.1) = r.1 := by
    rw [Nat.gcd_comm,mul_comm]
    exact Nat.gcd_mul_of_coprime_of_dvd (Nat.Coprime.of_dvd_left hs.2.1 hc.symm) hr.2.1
  have hnf : n.gcd (r.1*s.1) = s.1 := by
    rw [Nat.gcd_comm]
    exact Nat.gcd_mul_of_coprime_of_dvd (Nat.Coprime.of_dvd_left hr.2.1 hc) hs.2.1
  refine ⟨(r.1*s.1,t.val),?_,?_,?_⟩
  · have hi : m*n/(r.1*s.1) = g*f := by
      apply Nat.div_eq_of_eq_mul_right (mul_pos (Nat.pos_of_dvd_of_pos hr.2.1 hr.1)
        (Nat.pos_of_dvd_of_pos hs.2.1 hs.1))
      rw [mul_mul_mul_comm,split_index hr,split_index hs]
    refine ⟨mul_pos hr.1 hs.1,mul_dvd_mul hr.2.1 hs.2.1,?_⟩
    dsimp only
    rw [hi]
    refine ⟨Nat.Coprime.mul_left
      (hr.2.2.1.mul_right (Nat.Coprime.of_dvd hr.2.1 he hc))
      ((Nat.Coprime.of_dvd hs.2.1 hd hc.symm).mul_right hs.2.2.1),?_,?_⟩
    · rwa [mul_pow]
    rw [int_sq_dvd,mul_pow]
    exact (hq.pow 2 2).mul_dvd_of_dvd_of_dvd
      (int_sq_dvd.mp (cubic_lift t.property.1.symm hr.2.2.2.2))
      (int_sq_dvd.mp (cubic_lift t.property.2.symm hs.2.2.2.2))
  · apply Prod.ext hmf
    simp only [down,hmf]
    exact (show t.val % g^2 = r.2 % g^2 from t.property.1).trans (Nat.mod_eq_of_lt hr.2.2.2.1)
  · apply Prod.ext hnf
    simp only [down,hnf]
    exact (show t.val % f^2 = s.2 % f^2 from t.property.2).trans (Nat.mod_eq_of_lt hs.2.2.2.1)

end BeyondBox.TwistFrames
