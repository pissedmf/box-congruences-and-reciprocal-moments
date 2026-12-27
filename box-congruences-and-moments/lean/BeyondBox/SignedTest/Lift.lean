module

public import BeyondBox.MultiplierMoment.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Discrepancy persists under a lift in the correct direction
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


open MultiplierMoment

/-- The unrounded upper bound is enough. The carried integer quotient of
the product congruence labels both solutions. -/
theorem F_le_lift {q Q M N K : ℕ} {a A m : ℤ} {T : ℝ}
    (hq : 0 < q) (hQ : 0 < Q) (hm : 0 ≤ m)
    (he : (q:ℤ) * A = (Q:ℤ) * a + m)
    (hs : (Q:ℝ) * K + (m:ℝ) * M * N ≤ (q:ℝ) * T) :
    F q a (initial M) (initial N) (initial K) ≤
      F Q A (initial M) (initial N) (initial ⌊T⌋₊) := by
  let f (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
    (x.1, x.2.1, A*x.1*x.2.1 + Q*((x.2.2 - a*x.1*x.2.1) / q))
  have key (u v r : ℤ) (h : a*u*v ≡ r [ZMOD q]) :
      (q:ℤ) * (f (u,v,r)).2.2 = (Q:ℤ) * r + m*u*v := by
    have hd := Int.modEq_iff_dvd.mp h
    have hx := Int.mul_ediv_cancel_of_dvd hd
    simp only [f]
    linear_combination (u*v)*he + Q*hx
  unfold F
  apply card_le_card_of_injOn f
  · rintro ⟨u,v,r⟩ hx
    simp only [mem_coe,mem_filter,mem_product,mem_initial] at hx
    obtain ⟨⟨hu,hv,hr⟩,h⟩ := hx
    have heq := key u v r h
    have hq' : (0:ℤ) < q := by positivity
    have hQ' : (0:ℤ) < Q := by positivity
    have hp : 0 < (f (u,v,r)).2.2 := by
      apply pos_of_mul_pos_right _ hq'.le
      rw [heq]
      exact add_pos_of_pos_of_nonneg (mul_pos hQ' (by omega))
        (mul_nonneg (mul_nonneg hm (by omega)) (by omega))
    have hb : (q:ℤ) * (f (u,v,r)).2.2 ≤ (Q:ℤ) * K + m * M * N := by
      rw [heq]
      exact add_le_add (mul_le_mul_of_nonneg_left hr.2 hQ'.le)
        (mul_le_mul (mul_le_mul_of_nonneg_left hu.2 hm) hv.2 (by omega) (by positivity))
    have hb' : (q:ℝ) * ((f (u,v,r)).2.2:ℝ) ≤ (Q:ℝ) * K + (m:ℝ) * M * N :=
      by exact_mod_cast hb
    have hl := le_of_mul_le_mul_left (hb'.trans hs) (show (0:ℝ) < q by positivity)
    have hl' : ((f (u,v,r)).2.2).toNat ≤ ⌊T⌋₊ := by
      apply Nat.le_floor
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hp.le]
      exact hl
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_initial.mpr hu,mem_product.mpr
      ⟨mem_initial.mpr hv, mem_initial.mpr ⟨by omega,by omega⟩⟩⟩,?_⟩
    rw [Int.modEq_iff_dvd]
    simp only [f,add_sub_cancel_left]
    exact dvd_mul_right _ _
  · rintro ⟨u,v,r⟩ hx ⟨u',v',r'⟩ hy he'
    simp only [mem_coe,mem_filter] at hx hy
    have hk := key u v r hx.2
    have hk' := key u' v' r' hy.2
    have hu : u = u' := congrArg Prod.fst he'
    have hv : v = v' := congrArg (fun x => x.2.1) he'
    subst u' v'
    rw [he',hk'] at hk
    have hrr := mul_left_cancel₀ (show (Q:ℤ) ≠ 0 by positivity) (add_right_cancel hk)
    simp [hrr]

/-- Target length before rounding, on the sign chosen to move away from zero. -/
def targetReal (σ : ℤ) (ε : ℝ) (K q Q : ℕ) : ℝ :=
  (1 + σ*ε) * ((K:ℝ) * Q / q)

def target (σ : ℤ) (ε : ℝ) (K q Q : ℕ) : ℕ := ⌊targetReal σ ε K q Q⌋₊

theorem target_bounds {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/10)
    {K q Q : ℕ} (h : 1 ≤ ε * ((K:ℝ)*Q/q)) :
    (1-2*ε) * ((K:ℝ)*Q/q) ≤ target σ ε K q Q ∧
      (target σ ε K q Q : ℝ) ≤ (1+ε) * ((K:ℝ)*Q/q) := by
  have hp : 0 ≤ (K:ℝ)*Q/q := by positivity
  have hl : (1-ε) * ((K:ℝ)*Q/q) ≤ targetReal σ ε K q Q ∧
      targetReal σ ε K q Q ≤ (1+ε) * ((K:ℝ)*Q/q) := by
    unfold targetReal
    rcases hσ with rfl|rfl <;> push_cast <;>
      exact ⟨mul_le_mul_of_nonneg_right (by linarith) hp, mul_le_mul_of_nonneg_right (by linarith) hp⟩
  have hp' := (mul_nonneg (show 0 ≤ 1-ε by linarith) hp).trans hl.1
  unfold target
  exact ⟨by linarith [Nat.lt_floor_add_one (targetReal σ ε K q Q)],(Nat.floor_le hp').trans hl.2⟩

theorem D_pos {q M N K : ℕ} (hq : 0 < q) (hM : 0 < M) (hN : 0 < N) (hK : 0 < K) :
    0 < D q M N K := by unfold D; positivity

/-- Signed persistence for every individual nearby fraction. -/
theorem persist {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {ε L : ℝ} (hε : 0 < ε) (hgap : ε < L/10) (hl : L ≤ 1)
    {q Q M N K : ℕ} {a A m : ℤ}
    (hq : 0 < q) (hQ : 0 < Q) (hM : 0 < M) (hN : 0 < N) (hK : 0 < K)
    (hm : 0 ≤ m) (he : (q:ℤ) * A = (Q:ℤ) * a + σ*m)
    (hs : (m:ℝ) * M * N ≤ ε * K * Q) (h : 1 ≤ ε * ((K:ℝ)*Q/q))
    (hbad : L ≤ (σ:ℝ) * E q a M N K) :
    L/2 ≤ (σ:ℝ) * E Q A M N (target σ ε K q Q) := by
  have hε' : ε < 1/10 := by linarith
  have hD := D_pos hq hM hN hK
  let R := target σ ε K q Q
  have hp : 0 < (K:ℝ)*Q/q := by positivity
  have hq' : (0:ℝ) < q := by positivity
  obtain ⟨hlo,hhi⟩ := target_bounds hσ hε hε' h
  have hR : 0 < R := Nat.cast_pos.mp
    ((mul_pos (show 0 < 1-2*ε by linarith) hp).trans_le hlo)
  have hD' := D_pos hQ hM hN hR
  have hscale (c : ℝ) : (M:ℝ)*N*(c*((K:ℝ)*Q/q))/Q = c*D q M N K := by
    unfold D
    field_simp
  have hlo' : (1-2*ε)*D q M N K ≤ D Q M N R := by
    rw [← hscale,D]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo (by positivity)) (by positivity)
  have hhi' : D Q M N R ≤ (1+ε)*D q M N K := by
    rw [← hscale,D]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi (by positivity)) (by positivity)
  change _ ≤ _ * E Q A M N R
  unfold E at *
  rcases hσ with rfl|rfl
  · simp only [Int.cast_one,one_mul] at hbad he ⊢
    have hcount : (F q a (initial M) (initial N) (initial K) : ℝ) ≤
        F Q A (initial M) (initial N) (initial R) := by
      apply Nat.cast_le.mpr
      refine F_le_lift (T := targetReal 1 ε K q Q) hq hQ hm he ?_
      unfold targetReal
      rw [Int.cast_one,one_mul, show (q:ℝ) * ((1+ε) * ((K:ℝ)*Q/q)) = (1+ε) * ((K:ℝ)*Q)
        by field_simp]
      linarith
    rw [le_sub_iff_add_le,le_div_iff₀ hD] at hbad
    rw [le_sub_iff_add_le,le_div_iff₀ hD']
    have h₁ := mul_le_mul_of_nonneg_left hhi' (show 0 ≤ L/2+1 by linarith)
    have h₂ := mul_le_mul_of_nonneg_right
      (show (L/2+1)*(1+ε) ≤ L+1 by nlinarith only [hε,hgap,hl]) hD.le
    linarith
  · simp only [Int.cast_neg,Int.cast_one,neg_mul,one_mul] at hbad he ⊢
    have hcount : (F Q A (initial M) (initial N) (initial R) : ℝ) ≤
        F q a (initial M) (initial N) (initial K) := by
      apply Nat.cast_le.mpr
      have hu : (R:ℝ) ≤ (1-ε)*((K:ℝ)*Q/q) := by
        have hh := Nat.floor_le (mul_nonneg (show 0 ≤ 1-ε by linarith) hp.le)
        simpa [R,target,targetReal,sub_eq_add_neg] using hh
      have hm' := mul_le_mul_of_nonneg_left hu hq'.le
      rw [show (q:ℝ) * ((1-ε) * ((K:ℝ)*Q/q)) = (1-ε) * ((K:ℝ)*Q) by field_simp] at hm'
      have hz := F_le_lift (T := (K:ℝ)) (K := R) hQ hq hm
        (show (Q:ℤ) * a = q*A + m by linarith)
        (N := N) (M := M) (by linarith)
      simpa using hz
    rw [neg_sub,le_sub_comm,div_le_iff₀ hD] at hbad
    rw [neg_sub,le_sub_comm,div_le_iff₀ hD']
    have h₁ := mul_le_mul_of_nonneg_left hlo' (show 0 ≤ 1-L/2 by linarith)
    have h₂ := mul_le_mul_of_nonneg_right
      (show 1-L ≤ (1-L/2)*(1-2*ε) by nlinarith only [hε,hgap,hl]) hD.le
    linarith

end BeyondBox.SignedTest
