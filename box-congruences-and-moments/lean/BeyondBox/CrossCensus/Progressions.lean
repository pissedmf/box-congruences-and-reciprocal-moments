module

public import BeyondBox.CrossCensus.Pass

/-!
# Initial and divided crossing progressions
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossCensus

open BeyondBox.CrossBase BeyondBox.TwistAsymptotic

variable {A B : ℤ} {K : ℝ} {L P p : ℕ} {s : Scale} {z : Triple} {x : Row}

namespace Early

variable (e : Early A B K P s z)
include e

private lemma no_short {r v : ℕ} (hv : 0 < v) (hr' : (r:ℝ) ≤ s.t^20)
    (hv' : (v:ℝ) ≤ s.t^20) : ¬ Resonant s P z.j z.θ r v z.q :=
  e.excluded hv hr' hv' (dvd_refl _) (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ s.start)) (by simp)

lemma initial :
    |((base K s P z).card:ℝ) - main K s P z| ≤ s.W/s.t^14 := by
  have hr' : ((1:ℕ):ℝ) ≤ s.t^20 := by simpa using
    (one_le_pow₀ s.start : 1 ≤ s.t^20)
  have hv : ((1:ℕ):ℝ) ≤ s.t^270 := by simpa using
    (one_le_pow₀ s.start : 1 ≤ s.t^270)
  have ht := e.estimate z.j z.θ 1 1 z.q one_pos one_pos hv e.hz.q
    (by simp) (by simpa using pq_cop e.hz) (e.no_short one_pos hr' hr')
  simpa [base,main] using ht

private lemma restricted {r v : ℕ}
    (hr : 0 < r) (hv : 0 < v) (hv' : (v:ℝ) ≤ s.t^270)
    (hrp : r.Coprime P) (hrq : r.Coprime z.q)
    (hnr : ¬ Resonant s P z.j z.θ r v z.q) :
    ((rows K s P z.j z.θ r v z.q).card:ℝ) ≤
      main K s P z * (1 / ((r:ℝ)*v)) + (v:ℝ)⁻¹ * (s.W/s.t^14) := by
  have hh := e.estimate z.j z.θ r v z.q hr hv hv' e.hz.q hrp
    (Nat.coprime_mul_iff_left.mpr ⟨hrq,pq_cop e.hz⟩) hnr
  refine (sub_le_iff_le_add.mp (abs_le.mp hh).2).trans_eq ?_
  simp only [main,div_eq_mul_inv,mul_inv_rev]
  ring

lemma common_le (hPL : P = primorial L) (hp : p ∈ primes L (s.t^270)) :
    ((common K s P z p).card:ℝ) ≤
      main K s P z * (1/(p:ℝ)^2) + (p:ℝ)⁻¹ * (s.W/s.t^14) := by
  have ht := one_pos.trans_le s.start
  obtain ⟨hp',hl,hb⟩ := (mem_primes (by positivity)).mp hp
  have hcp : p.Coprime P := hp'.coprime_iff_not_dvd.mpr fun hd =>
    hl.not_ge ((small_prime hp').mp (hPL ▸ hd))
  unfold common
  split
  · next he =>
      have hc : p.Coprime z.q := he.1.of_dvd_right (dvd_mul_left _ _)
      simpa only [sq] using e.restricted hp'.pos hp'.pos hb hcp hc he.2
  · have hw := width s
    have hm : 0 ≤ main K s P z := main_nonneg e.hk
    rw [card_empty,Nat.cast_zero]
    positivity

private lemma divides_q (hp : p.Prime) (hd : p ∣ z.q) :
    ((divides K s P z p).card:ℝ) ≤ main K s P z * (p:ℝ)⁻¹ + s.W/s.t^14 := by
  rw [divides,ite_eq_left hd]
  rcases le_or_gt (p:ℝ) (s.t^20) with hb | hb
  · have hr' : ((1:ℕ):ℝ) ≤ s.t^20 := by simpa using
      (one_le_pow₀ s.start : 1 ≤ s.t^20)
    have hv := hb.trans (pow_le_pow_right₀ s.start (show 20 ≤ 270 by decide))
    have hu := e.restricted one_pos hp.pos hv (by simp) (by simp)
      (e.no_short hp.pos hr' hb)
    simp only [Nat.cast_one,one_mul,one_div] at hu
    have hw := width s
    have ht := one_pos.trans_le s.start
    refine hu.trans (add_le_add_right (mul_le_of_le_one_left (by positivity) ?_) _)
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hp.pos)
  · refine le_trans (CrossPrime.large e.hk e.tk hb e.hz _ ?_)
      (le_add_of_nonneg_left (mul_nonneg (main_nonneg e.hk) (by positivity)))
    intro x hx
    have h := mem_rows.mp hx
    refine ⟨⟨h.toInBox,h.rdvd,?_,h.unit,h.cong⟩,(dvd_mul_right p P).trans h.vdvd⟩
    rw [one_mul]
    exact (dvd_mul_left P p).trans h.vdvd

lemma divides_le (hp : p ∈ (z.j*z.q).primeFactors) :
    ((divides K s P z p).card:ℝ) ≤ main K s P z * (p:ℝ)⁻¹ + s.W/s.t^14 := by
  obtain ⟨hp',hd,-⟩ := Nat.mem_primeFactors.mp hp
  by_cases hq : p ∣ z.q
  · exact e.divides_q hp' hq
  have hj := (hp'.dvd_mul.mp hd).resolve_right hq
  have hcp := e.hz.away.of_dvd_left hd
  have hcq := hp'.coprime_iff_not_dvd.mpr hq
  have hr : (p:ℝ) ≤ s.t^20 :=
    (Nat.cast_le.mpr (Nat.le_of_dvd (jpos e.hz) hj)).trans (j_small e.ht e.hz)
  have hv : ((1:ℕ):ℝ) ≤ s.t^270 := by simpa using
    (one_le_pow₀ s.start : 1 ≤ s.t^270)
  have hv' : ((1:ℕ):ℝ) ≤ s.t^20 := by simpa using
    (one_le_pow₀ s.start : 1 ≤ s.t^20)
  rw [divides,ite_eq_right hq]
  simpa [one_div] using e.restricted hp'.pos one_pos hv hcp hcq (e.no_short one_pos hr hv')

end Early

end BeyondBox.CrossCensus
