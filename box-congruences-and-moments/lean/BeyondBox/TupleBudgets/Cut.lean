module

public import BeyondBox.TupleBudgets.Length
public import BeyondBox.TupleBudgets.PrimePower

/-!
# The small-prime cutoff uniform in the shifted tuple
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TupleBudgets

open BeyondBox.SiftTuples Real Filter

def depth (L : ℝ) : ℕ := ⌈4 * L / log 2⌉₊

def cut (L : ℝ) : ℕ := 4 * depth L + 8

def modelMajorant (P : ProductInput) (L : ℝ) := 8 / P.C * log L

structure Cut (P : ProductInput) (s : ℤ) (L : ℝ) : Prop where
  large : 2 ≤ L
  logLarge : 2 ≤ log L
  start : P.threshold ≤ log (cut L)
  finish : log (cut L) ≤ 2 * log L
  below : 2 * log L ≤ primeLimit L
  above : primeLimit L < L / 2
  shift : s.natAbs ≤ cut L
  distance : log s.natAbs ≤ L

theorem cut_eventually (P : ProductInput) (s : ℤ) :
    ∀ᶠ L : ℝ in atTop, Cut P s L := by
  let C := 4 * (4/log 2 + 1) + 8
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℝ), tendsto_log_atTop.eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_ge_atTop P.threshold,
    eventually_ge_atTop C, eventually_ge_atTop (s.natAbs:ℝ),
    absorb_constant 2 3 (by norm_num : (0:ℝ)<1)] with L hL hl ht hc hs hh
  have hp : 0 < L := by linarith
  have hd : 4*L ≤ (depth L:ℝ) * log 2 :=
    (div_le_iff₀ h₂).mp (Nat.le_ceil _)
  have hd' : L ≤ (depth L:ℝ) := by
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (α := ℝ) (depth L))]
  have hm : L ≤ (cut L:ℝ) := by unfold cut; push_cast; linarith
  have hu : (cut L:ℝ) ≤ L^2 := by
    have hx : (depth L:ℝ) < 4 * L / log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [mul_div_right_comm] at hx
    rw [pow_two]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hp.le)
    unfold C cut
    push_cast
    linarith
  have hs' : log s.natAbs ≤ L := by
    rcases Nat.eq_zero_or_pos s.natAbs with h | h
    · simpa [h] using hp.le
    · linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast h : (0:ℝ)<s.natAbs)]
  refine ⟨hL,hl,ht.trans (Real.log_le_log hp hm),?_,?_,?_,
    by exact_mod_cast hs.trans hm,hs'⟩
  · have hx := Real.log_le_log (hp.trans_le hm) hu
    simpa [Real.log_pow] using hx
  · have hz : 0 < log L := by linarith
    rw [primeLimit,le_div_iff₀ (by positivity)]
    rw [Real.rpow_one] at hh
    linarith
  · have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hl 2
    exact div_lt_div_of_pos_left hp (by norm_num) (by linarith)

namespace Cut

variable {P : ProductInput} {L : ℝ} {s : ℤ} (g : Cut P s L)

theorem cut_pos (L : ℝ) : 0 < cut L := by unfold cut; omega

theorem depth_le (L : ℝ) : 2 * depth L ≤ cut L := by unfold cut; omega

include g

theorem product_below {X : ℕ} (hx : 0 < X) (h : log X ≤ (6/5)*L) (hs : s ≠ 0) :
    X * s.natAbs < 2 ^ depth L := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hd : 4*L ≤ (depth L:ℝ)*log 2 := (div_le_iff₀ h₂).mp (Nat.le_ceil _)
  have hs' := Int.natAbs_pos.mpr hs
  have h₁ : (X:ℝ) * s.natAbs < (2:ℝ)^depth L := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_mul
      (by positivity) (by positivity),Real.log_pow]
    linarith [g.large,g.distance]
  exact_mod_cast h₁

theorem model_le {N X : ℕ} (hx : 0 < X) (h : log X ≤ (6/5)*L) (hs : s ≠ 0)
    (hn : 0 < N) (hne : N ≤ X) : model N s ≤ modelMajorant P L := by
  have hd := g.product_below hx h hs
  have hr := (hne.trans (Nat.le_mul_of_pos_right X (Int.natAbs_pos.mpr hs))).trans_lt hd
  have hh := model_bound (cut_pos L) hs g.shift hn hr le_rfl
  refine hh.trans ((mul_le_mul_of_nonneg_left (P.mertens (cut_pos L) g.start)
    (by norm_num : (0:ℝ)≤2)).trans ?_)
  have hc := P.positive
  unfold modelMajorant
  field_simp
  linarith [g.finish]

theorem extra {ι : Type*} [Fintype ι] {Ω : Finset (Option ι → ℕ)} {X : ℕ}
    (h : Support Ω s X L) (x : Ω) {p : ℕ} (hp : p ∈ logPrimes (primeLimit L)) :
    p < ((tupleProduct x:ℤ)+s).natAbs := by
  obtain ⟨h₀,h₁⟩ := logPrimes_mem.mp hp
  have h₂ := h₁.trans_lt (g.above.trans_le (h.distance _ x.prop))
  rw [h.value]
  exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast h₀.pos : (0:ℝ)<p)
    (by exact_mod_cast (mem_Ioc.mp (h.shifted _ x.prop)).1)).mp h₂

end Cut

end BeyondBox.TupleBudgets
