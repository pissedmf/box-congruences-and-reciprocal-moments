module

public import BeyondBox.Products
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The critical exponent for products has no uniform improvement
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.ArithmeticChart

open scoped Pointwise

def interval (p N : ℕ) : Finset (ZMod p) := (Icc 1 N).image fun i : ℕ => (i : ZMod p)

variable {p N r : ℕ}

theorem interval_card (h : N < p) : (interval p N).card = N := by
  rw [interval,card_image_iff.mpr]
  · simp
  · intro i hi j hj he
    have hi' := (mem_Icc.mp hi).2.trans_lt h
    have hj' := (mem_Icc.mp hj).2.trans_lt h
    exact (ZMod.val_natCast_of_lt hi').symm.trans
      ((congrArg ZMod.val he).trans (ZMod.val_natCast_of_lt hj'))

theorem interval_unit (h : N < p) : 0 ∉ interval p N := by
  intro hz
  obtain ⟨i,hi,he⟩ := mem_image.mp hz
  have hh := ZMod.val_natCast_of_lt ((mem_Icc.mp hi).2.trans_lt h)
  rw [he,ZMod.val_zero] at hh
  have := (mem_Icc.mp hi).1
  omega

theorem interval_doubling (p N : ℕ) : (interval p N + interval p N).card ≤ 2*N := by
  have hs : interval p N + interval p N ⊆ interval p (2*N) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [mem_Icc] at hi hj
    exact mem_image.mpr ⟨i+j,mem_Icc.mpr (by omega),Nat.cast_add _ _⟩
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

theorem interval_lower [Fact p.Prime] {γ η : ℝ}
    (he : η = ((r:ℝ)*γ-1)/2) (hg : γ < 1) (h₁ : 2 ≤ (p:ℝ)^γ) (h₂ : (2:ℝ)^r ≤ (p:ℝ)^η) :
    let S := interval p ⌊(p:ℝ)^γ⌋₊
    (S.card : ℝ) ≤ (p:ℝ)^γ ∧ (S+S).card ≤ 2*S.card ∧ 0 ∉ S ∧
    ∃ c : ZMod p, c ≠ 0 ∧ (p:ℝ)^η ≤
      (fibre (box fun _ : Fin r => S) (fun x => ∏ i, x i) c).card := by
  let N := ⌊(p:ℝ)^γ⌋₊
  intro S
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp' : 0 < (p:ℝ) := by linarith
  have hl : (N:ℝ) ≤ (p:ℝ)^γ := Nat.floor_le (by positivity)
  have hn : N < p := by
    have ht := Real.rpow_lt_rpow_of_exponent_lt hp hg
    rw [Real.rpow_one] at ht
    exact_mod_cast hl.trans_lt ht
  have hc : S.card = N := interval_card hn
  have hs : 0 ∉ S := interval_unit hn
  obtain ⟨c,hu,hf⟩ := some_large_fibre (fun _ : Fin r => S) (fun _ => hs)
  rw [card_box,prod_const,card_univ,Fintype.card_fin,hc] at hf
  refine ⟨by rwa [hc],by rw [hc];exact interval_doubling p N,hs,c,hu,?_⟩
  let Y := (fibre (box fun _ : Fin r => S) (fun x => ∏ i, x i) c).card
  have hk : (N:ℝ)^r ≤ (p:ℝ)*Y := by
    exact_mod_cast (hf.trans (Nat.mul_le_mul_right Y (Nat.sub_le _ _)))
  have hd : (p:ℝ)^γ ≤ 2*N := by
    have ht : (p:ℝ)^γ < (N:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  apply le_of_mul_le_mul_left _ hp'
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^r by positivity)
  calc
    _ ≤ (p:ℝ)^η * ((p:ℝ) * (p:ℝ)^η) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = (p:ℝ)^(γ*(r:ℝ)) := by
      rw [mul_left_comm,← Real.rpow_add hp',mul_comm,← Real.rpow_add_one hp'.ne']
      congr 1
      rw [he];ring
    _ = ((p:ℝ)^γ)^r := by rw [Real.rpow_mul hp'.le,Real.rpow_natCast]
    _ ≤ (2*(N:ℝ))^r := pow_le_pow_left₀ (by positivity) hd r
    _ = (2:ℝ)^r * (N:ℝ)^r := mul_pow _ _ _
    _ ≤ (2:ℝ)^r * ((p:ℝ)*Y) := mul_le_mul_of_nonneg_left hk (by positivity)

theorem sharp_product {r : ℕ} {γ : ℝ} (hγ : 1 < (r:ℝ)*γ) (hg : γ < 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ p : ℕ in atTop, ∀ _ : Fact p.Prime,
      let S := interval p ⌊(p:ℝ)^γ⌋₊
      (S.card : ℝ) ≤ (p:ℝ)^γ ∧ (S+S).card ≤ 2*S.card ∧ 0 ∉ S ∧
      ∃ c : ZMod p, c ≠ 0 ∧ (p:ℝ)^η ≤
        (fibre (box fun _ : Fin r => S) (fun x => ∏ i, x i) c).card := by
  let η := ((r:ℝ)*γ-1)/2
  have he : 0 < η := half_pos (sub_pos.mpr hγ)
  have h₀ : 0 < γ := by
    by_contra! h
    exact (zero_lt_one.trans hγ).not_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h)
  have ht (x : ℝ) (hx : 0 < x) : Tendsto (fun p : ℕ => (p:ℝ)^x) atTop atTop :=
    (tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop
  refine ⟨η,he,?_⟩
  filter_upwards [(ht γ h₀).eventually (eventually_ge_atTop 2),
    (ht η he).eventually (eventually_ge_atTop (2^r))] with p h₁ h₂ hp
  exact interval_lower rfl hg h₁ h₂

end BeyondBox.ArithmeticChart
