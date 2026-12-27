module

public import BeyondBox.LocalAssembly.Setup
public import BeyondBox.TupleBudgets.Estimates

/-!
# Uniform lengths for arbitrary open or closed subintervals
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh BeyondBox.SiftTuples BeyondBox.TupleBudgets Real

variable {ι : Type*} {I J : ι → Segment}

def Bounded (I J : ι → Segment) :=
  ∀ i, (I i).lo ≤ (J i).lo ∧ (J i).hi ≤ (I i).hi

theorem bounded_self (I : ι → Segment) : Bounded I I := fun _ => ⟨le_rfl, le_rfl⟩

theorem interior {A : Segment} {x : ℝ} (ha : A.lo < x) (hb : x < A.hi) : x ∈ A.carrier := by
  exact ⟨by split <;> linarith, by split <;> linarith⟩

theorem limits {A : Segment} {x : ℝ} (h : x ∈ A.carrier) : A.lo ≤ x ∧ x ≤ A.hi := by
  obtain ⟨hl,hr⟩ := h
  exact ⟨by split at hl <;> linarith, by split at hr <;> linarith⟩

theorem subset_limits {A B : Segment} (h : B.carrier ⊆ A.carrier)
    (hn : B.carrier.Nonempty) : A.lo ≤ B.lo ∧ B.hi ≤ A.hi := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨hx₁,hx₂⟩ := limits hx
  obtain ⟨ha,hb⟩ := limits (h hx)
  constructor
  · by_contra! hf
    obtain ⟨y,h₁,h₂⟩ := exists_between hf
    exact h₂.not_ge (limits (h (interior h₁ (h₂.trans_le (ha.trans hx₂))))).1
  · by_contra! hf
    obtain ⟨y,h₁,h₂⟩ := exists_between hf
    exact h₁.not_ge (limits (h (interior ((hx₁.trans hb).trans_lt h₁) h₂))).2

theorem unbounded_empty [Fintype ι] (J : Subboxes I) (h : ¬Bounded I J.val) :
    realVolume J.val = 0 ∧ ∀ x, ¬ inside J.val x := by
  obtain ⟨i, hi⟩ := not_forall.mp h
  have hn : ¬ (J.val i).carrier.Nonempty := fun ht => hi (subset_limits (J.prop i) ht)
  have he : (J.val i).lo = (J.val i).hi := by
    apply le_antisymm (J.val i).ordered
    by_contra! hh
    obtain ⟨x,ha,hb⟩ := exists_between hh
    exact hn ⟨x, interior ha hb⟩
  exact ⟨prod_eq_zero (mem_univ i) (show (J.val i).width = 0 by rw [Segment.width, he, sub_self]),
    fun x hx => hn ⟨_, hx i⟩⟩

theorem Bounded.width (h : Bounded I J) (i : ι) : (J i).width ≤ (I i).width :=
  sub_le_sub (h i).2 (h i).1

def heights (I : ι → Segment) (i : ι) : ℝ := 2 * (I i).width

theorem height_product [Fintype ι] (I : ι → Segment) :
    ∏ i, heights I i = 2 ^ Fintype.card ι * realVolume I := by
  simp only [heights, realVolume, prod_mul_distrib, prod_const, card_univ]

variable [Fintype ι] {Q X q : ℕ} {M α : ι → ℝ} {D L η ρ R : ℝ} {s : ℤ}

namespace Setup

variable (z : Setup Q X I M α s D L ρ η)
include z

theorem realHeight (i : ι) : 0 < heights I i := by
  unfold heights
  linarith [z.wide.realWidth i]

theorem major (h : Bounded I J) (i : ι) :
    (upper J i:ℝ) - lower J i ≤ heights I i := by
  change (J i).count ≤ 2 * (I i).width
  linarith [(abs_le.mp (J i).count_width_gap).2, h.width i,z.wide.realWidth i]

theorem integers (h : Bounded I J) (i : ι) :
    (0 < lower J i ∧ log (M i) - 1 ≤ log (lower J i)) ∧ (upper J i:ℝ) ≤ 2 * M i := by
  have h₁ : M i ≤ (lower J i:ℝ)+1 :=
    ((z.h.left i).trans (h i).1).trans (cutIndex_bounds _ (J i).pos).2
  have h₂ : 2 ≤ M i := by
    have hg := z.h.growth i
    rw [z.hl] at hg
    exact (log_le_log_iff (by norm_num) (z.h.positive i)).mp
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
        one_le_rpow z.one (z.h.exponent i).1.le])
  have hp : 0 < (lower J i:ℝ) := by linarith
  have hl := log_le_log (z.h.positive i)
    (show M i ≤ 2 * (lower J i:ℝ) by linarith)
  rw [log_mul (by norm_num) hp.ne'] at hl
  refine ⟨⟨Nat.cast_pos.mp hp, by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]⟩, ?_⟩
  have h₃ := (h i).2.trans (z.h.right i)
  unfold upper Segment.stop
  rw [Nat.cast_max]
  exact max_le ((cutIndex_bounds _ (J i).pos).1.trans ((J i).ordered.trans h₃))
    ((cutIndex_bounds _ ((J i).pos.trans_le (J i).ordered)).1.trans h₃)

theorem product_upper (hq : q ∈ Ico Q (2*Q)) (h : Bounded I J) :
    q * (∏ i, upper J i) ≤ X := by
  have hu : (q:ℝ) ≤ 2*Q := by exact_mod_cast (mem_Ico.mp hq).2.le
  have ht := mul_le_mul hu (prod_le_prod₀ (s := univ) (fun i _ => Nat.cast_nonneg (upper J i))
    (fun i _ => (z.integers h i).2)) (prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  rw [prod_mul_distrib, prod_const, card_univ, show 2 * (Q:ℝ) * (2 ^ Fintype.card ι * ∏ i, M i) =
    factor (Fintype.card ι) * scale Q M by unfold factor scale; rw [pow_succ]; ring,
    show scale Q M = exp L from (exp_log z.h.scale_pos).symm.trans (congrArg exp z.hl)] at ht
  have he : (q:ℝ) * ∏ i, (upper J i:ℝ) ≤ (X:ℝ) := by
    linarith [z.e.lower, mul_pos (zero_lt_one.trans_le (factor_large (Fintype.card ι))) (exp_pos L)]
  exact_mod_cast he

end Setup

end BeyondBox.LocalAssembly
