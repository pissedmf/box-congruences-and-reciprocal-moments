module

public import BeyondBox.HyperTranslate.Dyadic

/-!
# Group products as integers before reduction to residues
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Size (segmentN segment_card)
open HyperCompletion

variable {q Q A B X Y : ℕ}

def tauMax := envelope (fun j => (j.divisors.card : ℝ))

theorem subpower_tauMax : Subpower tauMax := subpower_tau.envelope

theorem product_sum_le (ha : A ≤ q) (hb : B ≤ q) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (∑ i ∈ segmentN A, ∑ j ∈ segmentN B, f (i*j)) ≤
      tauMax q * ∑ n ∈ segmentN (A*B), f n := by
  let S := segmentN A ×ˢ segmentN B
  let g := fun p : ℕ × ℕ => p.1*p.2
  have hg : ∀ p ∈ S, g p ∈ segmentN (A*B) := by
    intro p hp
    obtain ⟨hi, hj⟩ := mem_product.mp hp
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hi).1 (mem_Icc.mp hj).1,
      Nat.mul_le_mul (mem_Icc.mp hi).2 (mem_Icc.mp hj).2⟩
  rw [← sum_product' (s:=segmentN A) (t:=segmentN B), ← sum_fiberwise_of_maps_to hg, mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hn' := (mem_Icc.mp hn).1
  have hnq := (mem_Icc.mp hn).2.trans ((Nat.mul_le_mul ha hb).trans_eq (sq q).symm)
  have hc : (S.filter fun p => g p = n).card ≤ n.divisors.card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · rintro ⟨u,v⟩ hp
      exact Nat.mem_divisors.mpr ⟨⟨v, (mem_filter.mp hp).2.symm⟩, Nat.ne_of_gt hn'⟩
    · rintro ⟨u,v⟩ hp ⟨u',v'⟩ hp' h
      change u = u' at h
      subst u'
      have hu : 0 < u := (mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1).1
      have hv : u*v = u*v' := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
      exact Prod.ext rfl (Nat.mul_left_cancel hu hv)
  calc
    _ = ∑ _ ∈ S.filter (fun p => g p = n), f n :=
      sum_congr rfl fun _ hp => congrArg f (mem_filter.mp hp).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr hc).trans (le_envelope (fun j => (j.divisors.card:ℝ)) hn' hnq)) (hf n)

variable [NeZero Q]

def signedSum (f : ZMod Q → ℝ) (T : ℕ) : ℝ :=
  ∑ n ∈ segmentN T, (f n + f (-(n:ZMod Q)))

def cutoff (Q X : ℕ) := min (Q-1) (2*X)

theorem shell_segment (hQ : Q ≤ q) (hB : B ≤ q) (X : ℕ)
    (f : ZMod Q → ℝ) (hf : ∀ t, 0 ≤ f t) :
    (∑ k ∈ shell Q X, ∑ r ∈ segmentN B, f (k*r)) ≤
      tauMax q * signedSum f (cutoff Q X * B) := by
  refine (sum_shell_le (fun k : ZMod Q => ∑ r ∈ segmentN B, f (k*(r:ZMod Q)))
    (fun _ => sum_nonneg fun _ _ => hf _) X).trans ?_
  have ha : cutoff Q X ≤ q := (min_le_left _ _).trans ((Nat.sub_le _ _).trans hQ)
  have h := product_sum_le ha hB (fun n => f n + f (-(n:ZMod Q)))
    (fun _ => add_nonneg (hf _) (hf _))
  simpa only [signedSum, cutoff, Nat.cast_mul, neg_mul, sum_add_distrib] using h

theorem shell_product (hQ : Q ≤ q) (X Y : ℕ)
    (f : ZMod Q → ℝ) (hf : ∀ t, 0 ≤ f t) :
    (∑ h ∈ shell Q X, ∑ k ∈ shell Q Y, f (h*k)) ≤
      2 * (tauMax q * signedSum f (cutoff Q X * cutoff Q Y)) := by
  let B := cutoff Q Y
  have hb : B ≤ q := (min_le_left _ _).trans ((Nat.sub_le _ _).trans hQ)
  calc
    _ ≤ ∑ h ∈ shell Q X, ∑ j ∈ segmentN B, (f (h*j) + f (-(h*j))) := by
      refine sum_le_sum fun h _ => ?_
      refine (sum_shell_le (fun k : ZMod Q => f (h*k)) (fun _ => hf _) Y).trans_eq ?_
      exact sum_congr rfl fun j _ => by rw [mul_neg]
    _ ≤ tauMax q * signedSum (fun t => f t + f (-t)) (cutoff Q X * B) :=
      shell_segment hQ hb X (fun t => f t + f (-t)) (fun _ => add_nonneg (hf _) (hf _))
    _ = _ := by
      simp only [B, signedSum, neg_neg, sum_add_distrib]
      ring

omit [NeZero Q] in
theorem signedSum_intervals (f : ZMod Q → ℝ) (T : ℕ) :
    signedSum f T =
      (∑ n ∈ Ico (1:ℤ) (1+T), f n) +
      (∑ n ∈ Ico (-(T:ℤ)) (-(T:ℤ)+T), f n) := by
  rw [signedSum, sum_add_distrib]
  congr 1
  · refine sum_nbij' (fun n => (n:ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [segmentN, mem_Icc, mem_Ico] at hn ⊢
      omega
    · intro n hn
      simp only [segmentN, mem_Icc, mem_Ico] at hn ⊢
      omega
    · intros; omega
    · intro n hn
      rw [mem_Ico] at hn
      omega
    · intros; simp
  · refine sum_nbij' (fun n => -(n:ℤ)) (fun n => (-n).toNat) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [segmentN, mem_Icc, mem_Ico] at hn ⊢
      omega
    · intro n hn
      simp only [segmentN, mem_Icc, mem_Ico] at hn ⊢
      omega
    · intros; omega
    · intro n hn
      rw [mem_Ico] at hn
      omega
    · intros; simp

theorem short_product {L : ℕ → ℝ} {E : ℕ → ℕ → ℝ} {a : ℤ} {K : ℕ}
    (hl : Subpower L) (h : ShortBound L E)
    (h1 : 1 < Q) (hQ : Q ≤ q) (ha : IsCoprime a (Q:ℤ)) (hk : 0 < K)
    (he : 0 ≤ E Q K) (X Y : ℕ) :
    (∑ i ∈ shell Q X, ∑ j ∈ shell Q Y, ‖C a K (i*j)‖^2) ≤
      16 * tauMax q * L q * ((X:ℝ)*Y*Q/K + E Q K) := by
  let T := cutoff Q X * cutoff Q Y
  have ht : (T:ℝ) ≤ 4*X*Y := by
    have hu : T ≤ 2*X*(2*Y) := Nat.mul_le_mul (min_le_right _ _) (min_le_right _ _)
    exact_mod_cast hu.trans_eq (by ring : 2*X*(2*Y) = 4*X*Y)
  have hi := h q Q h1 hQ a ha K hk
  refine (shell_product hQ X Y (fun t => ‖C a K t‖^2) (fun _ => sq_nonneg _)).trans ?_
  rw [signedSum_intervals]
  have hq := h1.le.trans hQ
  have hm := subpower_tauMax.pos hq
  have hn := hl.pos hq
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (hi 1 T) (hi (-(T:ℤ)) T)) hm.le)
      (by norm_num : (0:ℝ) ≤ 2)) ?_
  have hb : (T:ℝ)*Q/K + E Q K ≤ 4*((X:ℝ)*Y*Q/K + E Q K) := by
    have hj := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg Q))
      (Nat.cast_nonneg K)
    rw [show 4*(X:ℝ)*Y*Q/K = 4*((X:ℝ)*Y*Q/K) by ring] at hj
    linarith only [hj, he]
  have hc := mul_le_mul_of_nonneg_left hb (mul_pos hm hn).le
  linarith

end BeyondBox.HyperTranslate
