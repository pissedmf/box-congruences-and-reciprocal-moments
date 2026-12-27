module

public import BeyondBox.CrossCensus.Pass

/-!
# Lifted square tests for primitive pairs
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossCensus

open BeyondBox.CrossBase BeyondBox.TwistAsymptotic

variable {A B : ℤ} {K : ℝ} {L P p : ℕ} {s : Scale} {z : Triple} {x : Row}

lemma rows_cost (I : Finset ℕ) (V : ℕ → Finset Row) (f : ℕ → ℝ)
    (h : ∀ i ∈ I, ((V i).card : ℝ) ≤ f i) :
    ((I.biUnion V).card : ℝ) ≤ ∑ i ∈ I, f i := by
  refine le_trans ?_ (sum_le_sum h)
  rw [← Nat.cast_sum]
  exact_mod_cast card_biUnion_le

lemma discr_good (hd : 4*A^3 + 27*B^2 ≠ 0)
    (hL : (4*A^3 + 27*B^2).natAbs ≤ L) (hl : L < p) :
    ¬ (p:ℤ) ∣ 4*A^3 + 27*B^2 := by
  intro h
  have hp := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_natCast] at hp
  exact hl.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hp).trans hL)

namespace Early

variable (e : Early A B K P s z)
include e

lemma lifted {θ : ℕ} (hp : p.Prime) (hpb : (p:ℝ) ≤ s.t^5)
    (hc : p.Coprime P) (hl : (z.q:ℤ)^2 ∣ (θ:ℤ)-z.θ) :
    ((rows K s P z.j θ 1 1 (p*z.q)).card:ℝ) ≤
      main K s P z * (1 / (p:ℝ)^2) + s.W/s.t^14 := by
  have hr : ((1:ℕ):ℝ) ≤ s.t^20 := by simpa using
    (one_le_pow₀ s.start : 1 ≤ s.t^20)
  have hv : ((1:ℕ):ℝ) ≤ s.t^270 := by simpa using
    (one_le_pow₀ s.start : 1 ≤ s.t^270)
  have hn : ((p*z.q:ℕ):ℝ) ≤ (z.q:ℝ)*s.t^20 := by
    rw [Nat.cast_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (hpb.trans (pow_le_pow_right₀ s.start (by decide))) (by positivity)
  have hn' : s.R ≤ ((p*z.q:ℕ):ℝ) :=
    e.hz.q.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hp.pos))
  have he := e.excluded one_pos hr hr (dvd_mul_left z.q p) hn hl
  have hcn : (1*P).Coprime (p*z.q) := by
    rw [one_mul]
    exact Nat.coprime_mul_iff_right.mpr ⟨hc.symm,pq_cop e.hz⟩
  have hh := e.estimate z.j θ 1 1 (p*z.q) one_pos one_pos hv hn' (by simp) hcn he
  refine (sub_le_iff_le_add.mp (abs_le.mp hh).2).trans_eq ?_
  simp only [main,Nat.cast_one,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,one_mul,mul_pow]
  ring

lemma squares_le (hPL : P = primorial L) (hd : 4*A^3 + 27*B^2 ≠ 0)
    (hL : (4*A^3 + 27*B^2).natAbs ≤ L) (hp : p ∈ primes L (s.t^5)) :
    ((squares A B K s P z p).card:ℝ) ≤
      3 * (main K s P z * (1 / (p:ℝ)^2) + s.W/s.t^14) := by
  have ht := one_pos.trans_le s.start
  obtain ⟨hp',hl,hb⟩ := (mem_primes (by positivity)).mp hp
  have hcp : p.Coprime P := hp'.coprime_iff_not_dvd.mpr fun hd =>
    hl.not_ge ((small_prime hp').mp (hPL ▸ hd))
  obtain ⟨S,hc,hθ,hcov⟩ := CrossPrime.lifts hp' (discr_good hd hL hl) (qpos e.hz) z.θ
  let f := fun θ => rows K s P z.j θ 1 1 (p*z.q)
  have hs : squares A B K s P z p ⊆ S.biUnion f := by
    intro x hx
    obtain ⟨hx',hcop,hbad⟩ := mem_filter.mp hx
    have h := mem_rows.mp hx'
    have hz : (z.q:ℤ)^2 ∣ (x.1:ℤ) - (z.θ:ℤ) * (b z x:ℤ) := by
      simpa [b,mul_assoc] using h.cong
    obtain ⟨y,hy,he⟩ := hcov x.1 (b z x) hcop hz hbad
    refine mem_biUnion.mpr ⟨y,hy,mem_rows.mpr ⟨h.toInBox,h.rdvd,h.vdvd,h.unit,?_⟩⟩
    simpa [b,mul_assoc] using he
  have hu := rows_cost S f (fun _ => main K s P z * (1 / (p:ℝ)^2) + s.W/s.t^14)
    (fun θ h => e.lifted hp' hb hcp (hθ θ h))
  rw [sum_const,nsmul_eq_mul] at hu
  have hm : 0 ≤ main K s P z := main_nonneg e.hk
  have hw := width s
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (hu.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (S.card:ℝ) ≤ 3) (by positivity)))

end Early

end BeyondBox.CrossCensus
