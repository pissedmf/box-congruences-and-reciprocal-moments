module

public import BeyondBox.CrossBase.Main

/-!
# Bounding the congruence rows with a large prime in the denominator
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossPrime

open TwistAsymptotic CrossBase

variable {A B : ℤ} {p P : ℕ} {s : Scale} {K M : ℝ} {z : Triple} {x : Row}

/-- The fixed congruences block every prime of the initial product. -/
theorem small (hp : p.Prime) (hd : p ∣ P) (h : Test K s P z.j z.θ 1 1 z.q x) :
    ¬(p:ℤ) ∣ G A B z x := by
  have hu : p ∣ x.2 := hd.trans (by simpa using h.vdvd)
  have hb : (p:ℤ) ∣ b z x := by
    exact_mod_cast (show p ∣ b z x from dvd_mul_of_dvd_right
      (hu.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) z.j)
  have ha : (p:ℤ) ∣ (x.1:ℤ)-1 := (show (p:ℤ) ∣ P by exact_mod_cast hd).trans h.unit
  have hv : (p:ℤ) ∣ G A B z x - 1 := by
    rw [show G A B z x - 1 = ((x.1:ℤ)-1) * ((x.1:ℤ)^2 + x.1 + 1) +
      b z x * (A*x.1*b z x + B*(b z x:ℤ)^2) by unfold G binary; ring]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
  intro he
  have hm : (p:ℤ) ∣ 1 := by simpa using dvd_sub he hv
  exact hp.not_dvd_one (by exact_mod_cast hm)

private theorem slots (hk : 1 ≤ K) (hg : Good A B P s z)
    (hm : 0 < M) (hp : M ≤ (p:ℝ)) (h : Test K s P z.j z.θ 1 1 z.q x) (hd : p ∣ x.2) :
    (x.1/z.q^2,x.2/p) ∈ range ⌈2*K⌉₊ ×ˢ Ioc 0 ⌊2*s.W/M⌋₊ := by
  have ht := zero_lt_one.trans_le s.start
  have hq : s.H ≤ ((z.q^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,Scale.H,show 1000 = 500*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (s.r.trans hg.q) _
  have hu : 0 < (x.2:ℝ) := ((pow_pos ht _).trans_le s.w).trans_le h.u
  have hv : 0 < x.2 := by exact_mod_cast hu
  refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr ?_),mem_Ioc.mpr ⟨?_,Nat.le_floor ?_⟩⟩
  · apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (z.q^2))
    rw [← Nat.cast_mul]
    refine (Nat.cast_le.mpr (Nat.div_mul_le_self _ _)).trans_lt (h.alt.trans_le ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hq (by linarith)
  · exact Nat.div_pos (Nat.le_of_dvd hv hd) (Nat.pos_of_dvd_of_pos hd hv)
  apply (le_div_iff₀ hm).mpr
  refine (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans ?_
  rw [← Nat.cast_mul,Nat.div_mul_cancel hd]
  exact h.ult.le

private theorem identified {y : Row} (hx : Test K s P z.j z.θ 1 1 z.q x)
    (hy : Test K s P z.j z.θ 1 1 z.q y) (hd : p ∣ x.2) (he : p ∣ y.2)
    (hu : (x.1/z.q^2,x.2/p) = (y.1/z.q^2,y.2/p)) : x = y := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj hu
  have h : x.2 = y.2 := by
    rw [← Nat.div_mul_cancel hd,hb,Nat.div_mul_cancel he]
  have hr : x.1 ≡ y.1 [MOD z.q^2] := by
    have hc := hx.cong
    rw [h] at hc
    rw [Nat.modEq_iff_dvd,Nat.cast_pow]
    simpa using dvd_sub hy.cong hc
  change x.1 % z.q^2 = y.1 % z.q^2 at hr
  exact Prod.ext ((Nat.mod_add_div x.1 (z.q^2)).symm.trans
    (by rw [ha,hr,Nat.mod_add_div])) h

theorem progression (hk : 1 ≤ K) (hm : 0 < M) (hp : M ≤ (p:ℝ))
    (hg : Good A B P s z) (T : Finset Row)
    (hT : ∀ x ∈ T, Test K s P z.j z.θ 1 1 z.q x ∧ p ∣ x.2) :
    (T.card:ℝ) ≤ 8*K*s.W/M := by
  have ht := zero_lt_one.trans_le s.start
  have hw := (pow_pos ht _).trans_le s.w
  have hc := card_le_card_of_injOn (fun x : Row => (x.1/z.q^2,x.2/p))
    (fun x hx => slots hk hg hm hp (hT x hx).1 (hT x hx).2)
    (fun x hx y hy => identified (hT x hx).1 (hT y hy).1 (hT x hx).2 (hT y hy).2)
  rw [card_product,card_range,Nat.card_Ioc,Nat.sub_zero] at hc
  have hb : (⌈2*K⌉₊ : ℝ) ≤ 4*K := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*K by linarith)]
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul]
  refine (mul_le_mul hb (Nat.floor_le (show 0 ≤ 2*s.W/M by positivity))
    (Nat.cast_nonneg _) (by linarith)).trans ?_
  exact le_of_eq (by ring)

end BeyondBox.CrossPrime
