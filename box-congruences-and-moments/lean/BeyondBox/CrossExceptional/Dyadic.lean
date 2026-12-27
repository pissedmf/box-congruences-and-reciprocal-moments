module

public import BeyondBox.CrossExceptional.Budget

/-!
# Dyadic prime groups and summed coefficients
-/

@[expose] public section

noncomputable section

open Finset Filter Real BeyondBox.CrossBase BeyondBox.TwistAsymptotic
open scoped Classical

namespace BeyondBox.CrossExceptional


variable {A B : ℤ} {K L : ℝ} {P : ℕ} {s : Scale}

def bins (s : Scale) : Finset GroupIndex :=
  Icc 1 ⌊2*s.J⌋₊ ×ˢ range (⌊log (s.t^270) / log 2⌋₊+1)

def scale (s : Scale) (i : GroupIndex) : ℝ := min ((2:ℝ)^i.2) (s.t^270)

theorem scale_one (s : Scale) (i : GroupIndex) : 1 ≤ scale s i :=
  le_min (one_le_pow₀ (by norm_num)) (one_le_pow₀ s.start)

theorem scale_le (s : Scale) (i : GroupIndex) : scale s i ≤ s.t^270 :=
  min_le_right _ _

theorem bin_mem {z : Triple} (hz : Good A B P s z) {p : ℕ} (hp : p.Prime)
    (hu : (p:ℝ) ≤ s.t^270) :
    ∃ i ∈ bins s, i.1 = z.j ∧ scale s i ≤ (p:ℝ) ∧ (p:ℝ) < 2*scale s i := by
  let k := Nat.log 2 p
  have hlo : (2:ℝ)^k ≤ p := by exact_mod_cast Nat.pow_log_le_self 2 hp.ne_zero
  have hhi : (p:ℝ) < 2*(2:ℝ)^k := by
    rw [mul_comm, ← pow_succ]
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  have hlog := log_le_log (by positivity) (hlo.trans hu)
  rw [log_pow] at hlog
  have hk := Nat.le_floor ((le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr hlog)
  have hm : scale s (z.j,k) = (2:ℝ)^k := min_eq_left (hlo.trans hu)
  exact ⟨(z.j,k), mem_product.mpr ⟨mem_Icc.mpr ⟨CrossSmall.jpos hz,
    Nat.le_floor hz.jlt.le⟩,mem_range.mpr (Nat.lt_succ_of_le hk)⟩,rfl,
    hm.le.trans hlo,hhi.trans_le (by rw [hm])⟩

theorem bin_weight (D : Budget A B K P s.t L) :
    (∑ _i ∈ bins s, (L^4)^3) ≤ s.t * (s.t^1000 / s.W^2) := by
  have hj : 0 ≤ s.J := (sq_nonneg _).trans s.j
  have hw := CrossSmall.wpos s
  have he : s.t^1000 / s.W^2 = s.J :=
    (div_eq_iff (by positivity : s.W^2 ≠ 0)).mpr (by rw [mul_comm s.J,s.denominator])
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hn := log_nonneg (one_le_pow₀ s.start : 1 ≤ s.t^270)
  have hb : ((⌊log (s.t^270) / log 2⌋₊:ℕ):ℝ) + 1 ≤ L^2 :=
    (add_le_add (Nat.floor_le (div_nonneg hn h2.le)) le_rfl).trans
      (by rw [add_comm]; exact D.dyadic)
  have hl := D.pos
  rw [he,sum_const,nsmul_eq_mul,bins,card_product,Nat.card_Icc,Nat.add_sub_cancel,
    card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ (2*s.J * L^2) * (L^4)^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (Nat.floor_le (by positivity)) hb
        (by positivity) (by positivity)) (by positivity)
    _ ≤ (L*s.J * L^2) * (L^4)^3 := by gcongr; exact D.large
    _ = L^15*s.J := by ring
    _ ≤ L^32*s.J := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ D.one (by decide)) hj
    _ = _ := by rw [D.power]

end BeyondBox.CrossExceptional
