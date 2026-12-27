module

public import BeyondBox.TwistPlanar.Scaling
public import BeyondBox.TwistPlanar.Euler

/-!
# Dividing out the content in a projective congruence lattice
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.TwistFrames BeyondBox.TwistDirections
open scoped Classical

namespace BeyondBox.TwistPlanar

def red (d e : ℕ) := d / Nat.gcd d e

theorem red_pos {d : ℕ} (hd : 0 < d) (e : ℕ) : 0 < red d e :=
  Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hd)

private theorem red_dvd {d : ℕ} (hd : 0 < d) (e : ℕ) (x : ℤ) :
    (d:ℤ) ∣ (e:ℤ)*x ↔ (red d e:ℤ) ∣ x := by
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_dvd]
  have h := Nat.gcd_pos_of_pos_left e hd
  unfold red
  constructor
  · intro he
    refine (Nat.coprime_div_gcd_div_gcd h).dvd_of_dvd_mul_left ?_
    apply Nat.dvd_of_mul_dvd_mul_left h
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact he
  intro he
  have hv := Nat.mul_dvd_mul (Nat.gcd_dvd_right d e) he
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hv

def times (e : ℕ) (v : Vec) : Vec := ((e:ℤ)*v.1,(e:ℤ)*v.2)

private theorem times_inj {e : ℕ} (he : 0 < e) : Function.Injective (times e) := by
  have h : (e:ℤ) ≠ 0 := by positivity
  intro v w h'
  exact Prod.ext (mul_left_cancel₀ h (congrArg Prod.fst h'))
    (mul_left_cancel₀ h (congrArg Prod.snd h'))

private theorem times_lat {d g : ℕ} (hd : 0 < d) (hg : 0 < g) (e r : ℕ) (v : Vec) :
    lat d g r (times e v) ↔ lat (red d e) (red g e) r v := by
  simp only [lat, times]
  rw [show (e:ℤ)*v.1 - (r:ℤ)*(e*v.2) = e * (v.1 - (r:ℤ)*v.2) by ring,
    red_dvd hd, red_dvd hg]

private theorem times_points {A B : ℤ} {η U : ℝ} {d g e : ℕ} (hd : 0 < d) (hg : 0 < g)
    (he : 0 < e) (r : ℕ) (v : Vec) :
    times e v ∈ points A B η U d g r ↔
      v ∈ points A B η (U/e) (red d e) (red g e) r := by
  have he' : emb (times e v) = (e:ℝ) • emb v := by simp [emb, times]
  rw [points_mem hd hg, points_mem (red_pos hd _) (red_pos hg _), times_lat hd hg,
    he', win_scale A B _ _ (by positivity)]

def content (v : Vec) := Nat.gcd v.1.natAbs v.2.natAbs

private theorem dvd_content {e : ℕ} {v : Vec} : e ∣ content v ↔ ∃ w, times e w = v := by
  rw [content, Nat.dvd_gcd_iff, ← Int.natCast_dvd, ← Int.natCast_dvd]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨(a,b), Prod.ext ha.symm hb.symm⟩
  rintro ⟨w,rfl⟩
  exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩

/-- Common divisibility by e amounts to a smaller region in a lattice
whose two congruence moduli are separately reduced. -/
theorem divided (A B : ℤ) (η U : ℝ) {d g e : ℕ} (hd : 0 < d) (hg : 0 < g) (he : 0 < e)
    (r : ℕ) :
    ((points A B η U d g r).filter fun v => e ∣ content v).card =
    (points A B η (U/e) (red d e) (red g e) r).card := by
  conv_rhs => rw [← card_image_of_injective _ (times_inj he)]
  apply congrArg Finset.card
  ext v
  rw [mem_image, mem_filter, dvd_content]
  constructor
  · rintro ⟨hv,w,rfl⟩
    exact ⟨w,(times_points hd hg he r w).mp hv,rfl⟩
  rintro ⟨w,hw,rfl⟩
  exact ⟨(times_points hd hg he r w).mpr hw,w,rfl⟩

private theorem content_bound {A B : ℤ} {η U : ℝ} {d g r N : ℕ} {v : Vec}
    (hv : v ∈ points A B η U d g r) (hN : U/η ≤ (N:ℝ)) :
    0 < content v ∧ content v ≤ N := by
  have h := (mem_filter.mp hv).2
  have h₂ : v.2 ≠ 0 := by
    intro he
    have hp : 0 < (Q A B v:ℝ) := (show 0 ≤ η^2 * U^4 by positivity).trans_lt
      (by rw [← emb_Q]; exact h.1.1)
    simp [Q, he] at hp
  have hp : 0 < v.2.natAbs := Int.natAbs_pos.mpr h₂
  have hb : |(v.2:ℝ)| ≤ (N:ℝ) := h.2.2.trans hN
  have hn : v.2.natAbs ≤ N := by
    have hh : |v.2| ≤ (N:ℤ) := by exact_mod_cast hb
    rwa [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
  exact ⟨Nat.gcd_pos_of_pos_right _ hp,(Nat.le_of_dvd hp (Nat.gcd_dvd_right _ _)).trans hn⟩

theorem content_sum (A B : ℤ) {η U : ℝ} {d g N : ℕ} (hd : 0 < d) (hg : 0 < g)
    (hN : U/η ≤ (N:ℝ)) (r : ℕ) :
    (((points A B η U d g r).filter VPrim).card:ℝ) =
    ∑ e ∈ Icc 1 N, mob e * ((points A B η (U/e) (red d e) (red g e) r).card:ℝ) := by
  let L := points A B η U d g r
  have he (v) (hv : v ∈ L) :
      (if VPrim v then (1:ℝ) else 0) =
      ∑ e ∈ Icc 1 N, if e ∣ content v then mob e else 0 := by
    have h := content_bound hv hN
    have hs := mob_sift (by decide : 0 < 1) h.1 h.2
    simp only [one_mul] at hs
    rw [hs]
    by_cases hc : VPrim v
    · rw [ite_eq_left hc, ite_eq_left (show content v = 1 from hc)]
    rw [ite_eq_right hc, ite_eq_right (show content v ≠ 1 from hc)]
  calc
    _ = ∑ v ∈ L, if VPrim v then (1:ℝ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      rw [sum_congr rfl he, sum_comm]
      apply sum_congr rfl
      intro e he'
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      exact congrArg (fun n : ℕ => mob e * (n:ℝ)) (divided A B η U hd hg (mem_Icc.mp he').1 r)

end BeyondBox.TwistPlanar
