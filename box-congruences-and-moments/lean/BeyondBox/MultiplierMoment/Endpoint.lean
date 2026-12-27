module

public import BeyondBox.MultiplierMoment.Subpower
public import BeyondBox.MultiplierMoment.Arithmetic

/-!
# A harmonic estimate for the combined frequency and first coordinate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open BeyondBox.Pairs BeyondBox.Pairs.Targets

open Size

variable {q : ℕ} [NeZero q] {a : ℤ} {T : ℝ}

def row (q : ℕ) [NeZero q] (a : ℤ) (N j : ℕ) : ℝ :=
  ‖progression ((a : ZMod q) * (j : ZMod q)) N‖

theorem row_nonneg (q : ℕ) [NeZero q] (a : ℤ) (N j : ℕ) : 0 ≤ row q a N j :=
  norm_nonneg _

theorem row_sum (ha : IsCoprime a (q : ℤ)) (N : ℕ) :
    ∑ j ∈ Ico 1 q, row q a N j ≤ (q : ℝ) * height q := by
  let g (j : ℕ) := ((a : ZMod q) * (j : ZMod q)).val
  have hu := (ZMod.isUnit_intCast_iff_isCoprime a q).mpr ha.symm
  have hi : Set.InjOn g (range q) := by
    intro x hx y hy he
    have he' := congrArg (fun n : ℕ => (n : ZMod q)) he
    simp only [g, ZMod.natCast_zmod_val, hu.mul_right_inj] at he'
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hx), ZMod.val_natCast_of_lt (mem_range.mp hy)]
      using congrArg ZMod.val he'
  have hs : Ico 1 q ⊆ range q := fun j hj => mem_range.mpr (mem_Ico.mp hj).2
  have hsub : (Ico 1 q).image g ⊆ Ico 1 q := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    refine mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr ?_, ZMod.val_lt _⟩
    intro h
    have h' := hi (hs hj) (mem_range.mpr (NeZero.pos q)) (show g j = g 0 by simpa [g] using h)
    exact (Nat.ne_of_gt (mem_Ico.mp hj).1) h'
  have ht := sum_le_sum_of_subset_of_nonneg (f := Targets.weight q) hsub
    (fun j _ _ => weight_nonneg q j)
  rw [sum_image (hi.mono hs)] at ht
  refine le_trans ?_ (ht.trans (total q))
  apply sum_le_sum
  intro j hj
  have h := geometric (hsub (mem_image_of_mem g hj)) N
  simpa only [row, g, ZMod.natCast_zmod_val] using h

theorem row_total (ha : IsCoprime a (q : ℤ)) (N : ℕ) :
    ∑ j ∈ range q, row q a N j ≤ N + (q : ℝ) * height q := by
  rw [← sum_range_add_sum_Ico _ (show 1 ≤ q from NeZero.pos q), sum_range_one]
  have hz : row q a N 0 = N := by simp [row]
  rw [hz]
  exact add_le_add_right (row_sum ha N) _

def cap (q M K w : ℕ) := min (K : ℝ) ((q : ℝ) * M / w)

theorem cap_nonneg (q M K w : ℕ) : 0 ≤ cap q M K w := by unfold cap; positivity

private def envelope (q : ℕ) [NeZero q] (a : ℤ) (M N K : ℕ) (x : ℕ × ℕ) : ℝ :=
  (if x.1 = 0 then if x.2 = 0 then 0 else (K : ℝ) else (M : ℝ) / x.1) * row q a N x.2

private theorem envelope_bound (M N K w : ℕ) (hw : 1 ≤ w) (a : ℤ) :
    cap q M K w * row q a N w ≤ envelope q a M N K (w / q, w % q) := by
  have hq := NeZero.pos q
  have he : row q a N (w % q) = row q a N w := by simp [row, ZMod.natCast_mod]
  simp only [envelope, he]
  refine mul_le_mul_of_nonneg_right ?_ (row_nonneg _ _ _ _)
  split
  · rename_i h
    have hr : w % q ≠ 0 := by
      intro hn
      have ht := Nat.mod_add_div w q
      rw [hn, h, mul_zero] at ht
      omega
    rw [ite_eq_right hr]
    exact min_le_left _ _
  rename_i h
  refine (min_le_right _ _).trans ?_
  have hv : (0 : ℝ) < (w / q : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hu : (0 : ℝ) < w := by positivity
  rw [div_le_div_iff₀ hu hv]
  have ht := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_div_le w q))
    (Nat.cast_nonneg (α := ℝ) M)
  rw [Nat.cast_mul] at ht
  linarith

theorem weighted_progression (ha : IsCoprime a (q : ℤ)) (M N K : ℕ) :
    ∑ w ∈ segmentN (q * M), cap q M K w * row q a N w ≤
      K * ((q : ℝ) * height q) + M * height M * (N + (q : ℝ) * height q) := by
  let g (w : ℕ) := (w / q, w % q)
  have hg : Set.InjOn g (segmentN (q * M)) := by
    intro x _ y _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact (Nat.mod_add_div x q).symm.trans (by rw [h1, h2, Nat.mod_add_div])
  have hs : (segmentN (q * M)).image g ⊆ (range (M + 1)) ×ˢ (range q) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    have ht := Nat.div_le_div_right (c := q) (mem_Icc.mp hw).2
    rw [Nat.mul_div_cancel_left _ (NeZero.pos q)] at ht
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ht),
      mem_range.mpr (Nat.mod_lt _ (NeZero.pos q))⟩
  have he := sum_le_sum_of_subset_of_nonneg (f := envelope q a M N K) hs (by
    intro x _ _
    refine mul_nonneg ?_ (row_nonneg _ _ _ _)
    split_ifs <;> positivity)
  rw [sum_image hg] at he
  refine (sum_le_sum (fun w hw => envelope_bound (q := q) M N K w (mem_Icc.mp hw).1 a)).trans
    (he.trans ?_)
  rw [sum_product, sum_range_succ']
  simp only [envelope, Nat.succ_ne_zero, ite_false, ite_true, Nat.cast_succ, ← Finset.mul_sum]
  rw [add_comm]
  apply add_le_add
  · rw [← sum_range_add_sum_Ico _ (show 1 ≤ q from NeZero.pos q), sum_range_one]
    simp only [ite_true, zero_mul, zero_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (row_sum ha N) (Nat.cast_nonneg K))
    rw [mul_sum]
    exact sum_le_sum fun j hj => by rw [ite_eq_right (Nat.ne_of_gt (mem_Ico.mp hj).1)]
  rw [← Finset.sum_mul]
  refine mul_le_mul ?_ (row_total ha N) (sum_nonneg fun _ _ => row_nonneg _ _ _ _)
    (mul_nonneg (Nat.cast_nonneg _) (hp _))
  have hh : ∑ i ∈ range M, (1 : ℝ) / (1 + i) ≤ height M := by
    unfold height
    linarith [Thin.harmonic M, Real.log_nonneg (by simp : (1 : ℝ) ≤ 1 + M)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg M))
  rw [mul_sum]
  exact sum_le_sum fun i _ => by rw [← mul_div_assoc, mul_one, add_comm (1 : ℝ)]

open BeyondBox.Pairs BeyondBox.Pairs.Targets

open Size
variable {M N K : ℕ}

theorem initial_sum {R : Type*} [AddCommMonoid R] (M : ℕ) (f : ℤ → R) :
    ∑ u ∈ initial M, f u = ∑ n ∈ segmentN M, f n := by
  symm
  refine sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    have := mem_Icc.mp hn
    exact mem_initial.mpr ⟨by omega, by omega⟩
  · intro x _ y _ h; exact Int.ofNat_inj.mp h
  intro u hu
  have := mem_initial.mp hu
  exact ⟨u.toNat, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

theorem initial_block (q M N K : ℕ) (a : ℤ) :
    (F q a (initial M) (initial N) (initial K) : ℝ) = block a 0 q M N K := by
  rw [F, ← sum_boole]
  simp only [sum_product, initial_sum, block, zero_add]
  simp only [sum_boole]

private theorem compressed (hT : Cost (q * M) T) (ha : IsCoprime a (q : ℤ)) (N K : ℕ) :
    ∑ h ∈ Ico 1 q, ∑ u ∈ segmentN M,
      min (K : ℝ) ((q : ℝ) / h) * row q a N (h * u) ≤
      T * (K * ((q : ℝ) * height q) + M * height M * (N + (q : ℝ) * height q)) := by
  let s := (Ico 1 q) ×ˢ segmentN M
  have hs (x : ℕ × ℕ) (hx : x ∈ s) : 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ x.1 * x.2 ≤ q * M := by
    obtain ⟨hl, hr⟩ := mem_product.mp hx
    obtain ⟨h1, h2⟩ := mem_Ico.mp hl
    obtain ⟨h3, h4⟩ := mem_Icc.mp hr
    exact ⟨h1, h3, Nat.mul_le_mul h2.le h4⟩
  have ht := sum_fibres_le (s := s) (t := segmentN (q * M)) (T := T)
    (fun x => x.1 * x.2)
    (fun x hx => mem_Icc.mpr ⟨Nat.mul_pos (hs x hx).1 (hs x hx).2.1, (hs x hx).2.2⟩)
    (fun w hw => product_fibre hT Prod.fst Prod.snd hs
      (fun _ _ _ _ h1 h2 => Prod.ext h1 h2) w (mem_Icc.mp hw).2)
    (fun w => cap q M K w * row q a N w)
    (fun _ _ => mul_nonneg (cap_nonneg _ _ _ _) (row_nonneg _ _ _ _))
  unfold s at ht
  rw [sum_product] at ht
  refine le_trans ?_ (ht.trans (mul_le_mul_of_nonneg_left (weighted_progression ha M N K) hT.pos.le))
  refine sum_le_sum fun h hh => sum_le_sum fun u hu => mul_le_mul_of_nonneg_right ?_
    (row_nonneg _ _ _ _)
  apply min_le_min le_rfl
  have hp : (0 : ℝ) < h := by exact_mod_cast (mem_Ico.mp hh).1
  have hu' : (0 : ℝ) < u := by exact_mod_cast (mem_Icc.mp hu).1
  rw [Nat.cast_mul, div_le_div_iff₀ hp (by positivity)]
  rw [mul_left_comm (q : ℝ), mul_comm ((q : ℝ) * M) (h : ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Icc.mp hu).2)
    (Nat.cast_nonneg q)) hp.le

private def term (q : ℕ) [NeZero q] (a : ℤ) (M N K h : ℕ) :=
  ∑ u ∈ segmentN M, min (K : ℝ) ((q : ℝ) / h) * row q a N (h * u)

private theorem pair_mode {h : ℕ} (hh : h ∈ Ico 1 q) (a : ℤ) (M N K : ℕ) :
    ‖mode q a 0 M N K h‖ ≤ term q (-a) M N K h + term q a M N K (q - h) := by
  have ht : ‖progression (h : ZMod q) K‖ ≤ K := by
    refine (norm_sum_le _ _).trans ?_
    simp [unit, segment_card]
  have hw : ‖progression (h : ZMod q) K‖ ≤
      min (K : ℝ) ((q : ℝ) / h) + min (K : ℝ) ((q : ℝ) / (q - h : ℕ)) := by
    have hu := geometric hh K
    unfold Targets.weight at hu
    have h1 := Nat.cast_nonneg (α := ℝ) K
    have h2 : 0 ≤ (q : ℝ) / h := by positivity
    have h3 : 0 ≤ (q : ℝ) / (q - h : ℕ) := by positivity
    rcases min_choice (K : ℝ) ((q : ℝ) / h) with e | e <;> rw [e] <;>
      rcases min_choice (K : ℝ) ((q : ℝ) / (q - h : ℕ)) with d | d <;> rw [d] <;> linarith
  rw [mode, norm_mul, norm_mul, unit, one_mul]
  refine (mul_le_mul hw (norm_sum_le _ _) (norm_nonneg _) ((norm_nonneg _).trans hw)).trans ?_
  rw [add_mul, mul_sum, mul_sum, term, term]
  apply add_le_add
  · exact sum_le_sum fun u _ => by simp [row, mul_assoc]
  exact sum_le_sum fun u _ => by
    simp [row, Nat.cast_sub (mem_Ico.mp hh).2.le, mul_assoc]

theorem harmonic_end (hT : Cost (q * M) T) (ha : IsCoprime a (q : ℤ)) (N K : ℕ) :
    |(q : ℝ) * F q a (initial M) (initial N) (initial K) - K * (M : ℝ) * N| ≤
      2 * T * (K * ((q : ℝ) * height q) + M * height M * (N + (q : ℝ) * height q)) := by
  rw [initial_block, ← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rw [expansion]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun h hh => pair_mode hh a M N K).trans ?_)
  have he : (∑ h ∈ Ico 1 q, term q a M N K (q - h)) =
      ∑ h ∈ Ico 1 q, term q a M N K h := by
    have hv (i) (hi : i ∈ Ico 1 q) : q - i ∈ Ico 1 q ∧ q - (q - i) = i := by
      have := mem_Ico.mp hi
      exact ⟨mem_Ico.mpr (by omega), by omega⟩
    exact sum_bij' (fun i _ => q - i) (fun i _ => q - i)
      (fun _ hi => (hv _ hi).1) (fun _ hi => (hv _ hi).1) (fun _ hi => (hv _ hi).2)
      (fun _ hi => (hv _ hi).2) (fun _ _ => rfl)
  rw [sum_add_distrib, he]
  exact (add_le_add (compressed hT ha.neg_left N K) (compressed hT ha N K)).trans_eq (by ring)

open Filter

theorem endBound : EndBound := by
  intro C ε hc he
  have hc' := zero_lt_one.trans_le hc
  filter_upwards [eventually_cost 5 3 (2 * C) he, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop C), eventually_gt_atTop 0] with N h hC hn
  obtain ⟨T, hT, hT'⟩ := h
  intro M K q a _ hM hk hq hs ha
  have : NeZero q := ⟨hq.ne'⟩
  have hm : M ≤ N ^ 2 := by
    have hh : (M : ℝ) ≤ (N : ℝ)^2 := hM.trans (by rw [sq]; gcongr)
    exact_mod_cast hh
  have hq' : q ≤ N ^ 3 := by rw [pow_succ]; exact hs.trans (Nat.mul_le_mul_right _ hm)
  have hb : q * M ≤ N ^ 5 := by rw [show (5 : ℕ) = 3 + 2 by decide, pow_add]; exact Nat.mul_le_mul hq' hm
  have ht := hT.pos
  have hdo : 0 < D q M N K := by
    have hs' := hq.trans_le hs
    rw [D, ← Nat.cast_mul]
    positivity
  have hu := hT.harm q (hq'.trans (Nat.pow_le_pow_right hn (by decide : 3 ≤ 5)))
  have hv := hT.harm M (hm.trans (Nat.pow_le_pow_right hn (by decide : 2 ≤ 5)))
  rw [E, div_sub_one hdo.ne', abs_div, abs_of_pos hdo]
  apply div_le_div_of_nonneg_right _ hdo.le
  have hqr : (0 : ℝ) < q := by positivity
  rw [← mul_le_mul_iff_right₀ hqr, ← abs_of_pos hqr, ← abs_mul, abs_of_pos hqr,
    mul_sub, D, mul_div_cancel₀ _ hqr.ne', show (M : ℝ) * N * K = K * (M : ℝ) * N by ring]
  refine (harmonic_end (hT.mono hb) ha N K).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT'
    (by positivity : 0 ≤ (N : ℝ) + K + (N : ℝ)^2 / q)) hqr.le)
  have hpq := hp q
  have hpm := hp M
  have haux : 2 * T * (K * ((q : ℝ) * height q) +
      M * height M * (N + (q : ℝ) * height q)) ≤
      2 * T * (K * ((q : ℝ) * T) + (C * N) * T * (N + (q : ℝ) * T)) := by
    gcongr
  refine haux.trans ?_
  rw [show (q : ℝ) * (2 * C * T ^ 3 * (N + K + (N : ℝ)^2 / q)) =
      2 * T * (K * (q * (C * T^2)) + (C * N) * T^2 * N + (C * N) * T * (q * T)) by
      field_simp; ring]
  rw [mul_add ((C * N) * T), ← add_assoc, mul_assoc (C * N) T (N : ℝ)]
  have htt := le_self_pow₀ hT.one (by decide : (2 : ℕ) ≠ 0)
  have hct : T ≤ C * T ^ 2 := htt.trans (le_mul_of_one_le_left (sq_nonneg _) hc)
  rw [mul_assoc (C * N) (T ^ 2) (N : ℝ)]
  gcongr

end BeyondBox.MultiplierMoment
