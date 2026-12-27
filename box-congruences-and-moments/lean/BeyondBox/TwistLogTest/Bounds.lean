module

public import BeyondBox.TwistLogTest.Grid
public import Mathlib.Data.Nat.Sqrt

/-!
# Quantitative bounds for the sieve box
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest

structure Box (W H J m : ℕ) : Prop where
  wpos : 0 < W
  hpos : 0 < H
  jpos : 0 < J
  mpos : 0 < m
  span : m^2 * J ≤ H
  wide : 1000000 * (26*W*H) ≤ J^2

lemma Box.le_H {W H J m : ℕ} (h : Box W H J m) : m ≤ H ∧ J ≤ H := by
  have ht := Nat.mul_pos (pow_pos h.mpos 2) h.jpos
  exact ⟨(Nat.le_of_dvd ht (dvd_mul_of_dvd_left (dvd_pow_self m two_ne_zero) J)).trans h.span,
    (Nat.le_of_dvd ht (dvd_mul_left _ _)).trans h.span⟩

lemma Box.row_range {W H J m i : ℕ} (h : Box W H J m) (hi : i < H) :
    W*H ≤ row W H i ∧ row W H i ≤ 2*W*H := by
  have hi' := Nat.mul_le_mul_left W (show i+1 ≤ H from hi)
  rw [Nat.mul_succ] at hi'
  have := h.wpos
  unfold row
  rw [mul_assoc]
  omega

lemma Box.col_range {W H J i j : ℕ} {v : Quad} {r : ℕ → ℕ}
    (h : Box W H J (modulus v)) (hr : Grid W H v r) (hj : j < J) :
    W*H ≤ col W H (modulus v) r i j ∧ col W H (modulus v) r i j ≤ 2*W*H := by
  have hh := Nat.mul_le_mul_left (W*modulus v^2) (show j+1 ≤ J from hj)
  rw [Nat.mul_succ, mul_assoc W (modulus v^2) J] at hh
  have h' := Nat.mul_le_mul_left W h.span
  have := hr.small i
  unfold col
  rw [mul_assoc 2 W H]
  omega

theorem card_cover_le {α β : Type*} {s : Finset α} {t : Finset β}
    (bad : β → Finset α) (hs : ∀ x ∈ s, ∃ b ∈ t, x ∈ bad b) :
    (s.card : ℝ) ≤ ∑ b ∈ t, ((bad b).card : ℝ) := by
  simpa using sum_cover_le (s := s) (t := t) bad (fun _ => 1) (by simp) hs

lemma card_bundle_real {α β : Type*} (s : Finset α) (f : α → Finset β) :
    ((bundle s f).card : ℝ) = ∑ i ∈ s, ((f i).card : ℝ) := by
  simpa using sum_bundle s f (fun _ => (1 : ℝ))

def largePrimes (W T : ℕ) : Finset ℕ :=
  (Icc 1 T).filter fun p => Nat.Prime p ∧ 1000 < p ∧ p.Coprime W

lemma largePrimes_card (W T : ℕ) : (largePrimes W T).card ≤ T := by
  exact (card_filter_le _ _).trans (by simp)

lemma largePrimes_sum (W T : ℕ) : ∑ p ∈ largePrimes W T, wt p ^ 2 ≤ 1 / 1000 :=
  wt_sq_sum_le fun _ h => (mem_filter.mp h).2.2.1

private lemma common_term {H J : ℝ} (hJ : 0 < J) (hle : J ≤ H)
    {w : ℝ} (hw : 0 ≤ w) :
    (H*w+1)*(J*w+1) ≤ 2*H*J*w^2 + 2*(H/J) := by
  have hh : 0 ≤ H := hJ.le.trans hle
  have he : H*w+1 ≤ H/J * (J*w+1) := by
    rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hJ.ne', mul_one]
    exact add_le_add le_rfl ((one_le_div hJ).mpr hle)
  calc
    _ ≤ (H/J * (J*w+1)) * (J*w+1) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = H/J * (J*w+1)^2 := by ring
    _ ≤ H/J * (2*(J*w)^2+2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (J*w-1)]) (by positivity)
    _ = _ := by field_simp

lemma Box.common_sum {W H J m : ℕ} (h : Box W H J m) (D : ℕ) :
    ∑ p ∈ largePrimes D (2*W*H), ((H:ℝ)*wt p+1)*(J*wt p+1) ≤
      (H:ℝ)*J/100 := by
  let s := largePrimes D (2*W*H)
  have hJ : (0:ℝ) < J := by exact_mod_cast h.jpos
  have hle : (J:ℝ) ≤ H := by exact_mod_cast h.le_H.2
  have hs : (s.card:ℝ) * 1000 ≤ (J:ℝ)^2 := by
    have hh := largePrimes_card D (2*W*H)
    exact_mod_cast (show s.card * 1000 ≤ J^2 by unfold s; linarith [h.wide])
  calc
    _ ≤ ∑ p ∈ s, (2*(H:ℝ)*J*wt p^2 + 2*((H:ℝ)/J)) :=
      sum_le_sum fun p _ => common_term hJ hle (wt_nonneg p)
    _ = 2*(H:ℝ)*J*(∑ p ∈ s, wt p^2) + 2*(H:ℝ)*s.card/J := by
      rw [sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul]; ring
    _ ≤ 2*(H:ℝ)*J*(1/1000) + 2*(H:ℝ)*J/1000 := by
      refine add_le_add (mul_le_mul_of_nonneg_left (largePrimes_sum _ _) (by positivity)) ?_
      rw [div_le_iff₀ hJ]
      linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) H)]
    _ ≤ _ := by linarith [show 0 ≤ (H:ℝ)*J by positivity]

lemma Box.square_sum {W H J m : ℕ} (h : Box W H J m) :
    ∑ p ∈ largePrimes W (Nat.sqrt (26*W*H)), ((J:ℝ)*wt (p^2)+1) ≤ (J:ℝ)/100 := by
  let t := Nat.sqrt (26*W*H)
  have ht : (1000*t)^2 ≤ J^2 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_left (1000^2) (Nat.sqrt_le' _)).trans h.wide
  have hle : 1000*t ≤ J := (Nat.pow_le_pow_iff_left two_ne_zero).mp ht
  have hc : ((largePrimes W t).card : ℝ) * 1000 ≤ J := by
    exact_mod_cast (show (largePrimes W t).card * 1000 ≤ J by
      linarith [largePrimes_card W t])
  have hw (p : ℕ) : wt (p^2) = wt p ^ 2 := by simp [wt]
  simp only [hw, sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul, mul_one]
  linarith [mul_le_mul_of_nonneg_left (largePrimes_sum W t) (Nat.cast_nonneg (α := ℝ) J),
    Nat.cast_nonneg (α := ℝ) J]



def rows (W H m : ℕ) : Finset ℕ :=
  (range H).filter fun i => (row W H i).Coprime m

def primitiveGrid (W H J m : ℕ) (r : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  ((rows W H m) ×ˢ range J).filter fun x =>
    (row W H x.1).Coprime (col W H m r x.1 x.2)

lemma rows_count {W H J Y : ℕ} {v : Quad} (hv : Pack W Y v)
    (h : Box W H J (modulus v)) :
    (4/5 : ℝ)*H ≤ (rows W H (modulus v)).card := by
  let m := modulus v
  let s := (range H).filter fun i => ¬(row W H i).Coprime m
  let bad := fun p : ℕ => (range H).filter fun i => p ∣ row W H i
  have hcover : (s.card : ℝ) ≤ ∑ p ∈ m.primeFactors, ((bad p).card : ℝ) := by
    refine card_cover_le bad fun i hi => ?_
    obtain ⟨hi', hn⟩ := mem_filter.mp hi
    obtain ⟨p,hp,hpi,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpm,hv.pos.ne'⟩,mem_filter.mpr ⟨hi',hpi⟩⟩
  have hcount (p) (hp : p ∈ m.primeFactors) :
      ((bad p).card : ℝ) ≤ 2*H*wt p := by
    obtain ⟨hp',hpm,_⟩ := Nat.mem_primeFactors.mp hp
    have hc : p.Coprime W := Nat.Coprime.of_dvd_left hpm hv.cop
    have hle : (p:ℝ) ≤ H := by exact_mod_cast (Nat.le_of_dvd hv.pos hpm).trans h.le_H.1
    have h1 : (1:ℝ) ≤ H * wt p := by
      rw [wt, mul_one_div]
      exact (one_le_div (by exact_mod_cast hp'.pos)).mpr hle
    refine (simple_progression_le (a := 1+W*H) (N := H) hp'.pos hc ?_).trans (by linarith)
    intro i hi
    exact ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have h' := hcover.trans (sum_le_sum hcount)
  rw [← Finset.mul_sum] at h'
  have hc : ((rows W H m).card : ℝ) + s.card = H := by
    exact_mod_cast (card_filter_add_card_filter_not (s := range H)
      (fun i => (row W H i).Coprime m)).trans (card_range H)
  have hl : ∑ p ∈ m.primeFactors, wt p ≤ 1/10 := hv.spread
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) H)]

lemma primitive_count {W H J Y : ℕ} {v : Quad} (hW : SmallMod W) (hv : Pack W Y v)
    (h : Box W H J (modulus v)) (r : ℕ → ℕ) :
    (3/4:ℝ)*H*J ≤ (primitiveGrid W H J (modulus v) r).card := by
  let m := modulus v
  let R := rows W H m
  let u := row W H
  let b := col W H m r
  let s := (R ×ˢ range J).filter fun x => ¬(u x.1).Coprime (b x.1 x.2)
  let I := fun p : ℕ => (range H).filter fun i => p ∣ u i
  let F := fun (p i : ℕ) => (range J).filter fun j => p ∣ b i j
  let bad := fun p => bundle (I p) (F p)
  let D := W*m
  let ps := largePrimes D (2*W*H)
  have cover : (s.card : ℝ) ≤ ∑ p ∈ ps, ((bad p).card : ℝ) := by
    refine card_cover_le bad fun x hx => ?_
    obtain ⟨hx', he⟩ := mem_filter.mp hx
    obtain ⟨hi,hj⟩ := mem_product.mp hx'
    obtain ⟨hi',hco⟩ := mem_filter.mp hi
    obtain ⟨p,hp,hpu,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
    have hpn : ¬p ∣ W := fun h' => hp.ne_one
      (Nat.dvd_one.mp (((row_mod W H x.1).dvd_iff h').mp hpu))
    have hi0 : 1000 < p := by
      by_contra! h'
      exact hpn (hW.dvd hp.pos h')
    have hple := (Nat.le_of_dvd (show 0 < u x.1 by unfold u row; omega) hpu).trans
      (h.row_range (mem_range.mp hi')).2
    have hh : p.Coprime D := (hp.coprime_iff_not_dvd.mpr hpn).mul_right
      (Nat.Coprime.of_dvd_left hpu hco)
    exact ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hple⟩,hp,hi0,hh⟩,
      mem_bundle.mpr ⟨mem_filter.mpr ⟨hi',hpu⟩,mem_filter.mpr ⟨hj,hpb⟩⟩⟩
  have each (p) (hp : p ∈ ps) :
      ((bad p).card : ℝ) ≤ ((H:ℝ)*wt p+1)*(J*wt p+1) := by
    obtain ⟨hp',_,hc⟩ := (mem_filter.mp hp).2
    obtain ⟨hw,hm⟩ := Nat.coprime_mul_iff_right.mp hc
    have hI : ((I p).card:ℝ) ≤ (H:ℝ)*wt p+1 :=
      simple_progression_le (a := 1+W*H) hp'.pos hw fun _ hi =>
        ⟨mem_range.mp (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
    have hF (i) : ((F p i).card:ℝ) ≤ (J:ℝ)*wt p+1 :=
      simple_progression_le (a := W*H+r i) hp'.pos (hw.mul_right (hm.pow_right 2)) fun _ hj =>
        ⟨mem_range.mp (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩
    unfold bad
    rw [card_bundle_real]
    refine (sum_le_sum fun i _ => hF i).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hI (by have := wt_nonneg p; positivity)
  have hbad := (cover.trans (sum_le_sum each)).trans (h.common_sum D)
  have heq : ((primitiveGrid W H J m r).card:ℝ) + s.card = (R.card:ℝ)*J := by
    exact_mod_cast (card_filter_add_card_filter_not (s := R ×ˢ range J)
      (fun x => (u x.1).Coprime (b x.1 x.2))).trans (by rw [card_product,card_range])
  have h0 : (4/5:ℝ)*H ≤ R.card := rows_count hv h
  linarith [mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg (α := ℝ) J),
    show 0 ≤ (H:ℝ)*J by positivity]


end BeyondBox.TwistLogTest
