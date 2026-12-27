module

public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Moving supports of minimal dimension
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.MovingSupports

variable {P Y : Type}

/-- The rational traces of geometric supports and bounded-degree cuts. -/
structure SupportSystem (P Y : Type) where
  dim : Y → ℕ
  degree : Y → ℕ
  points : Y → Set P
  ambient : Y
  full : ∀ x : P, x ∈ points ambient
  singleton : ∀ y, dim y = 0 → (points y).Subsingleton
  cut : ℕ → Set P → Prop

namespace SupportSystem

variable (S : SupportSystem P Y)

/-- Bounded decomposition of a proper cut into lower-dimensional rational
supports. The number of pieces and their degrees must be uniform. -/
def Decomposition : Prop :=
  ∀ B D : ℕ, ∃ K : ℕ, ∀ y : Y, S.degree y ≤ B →
    ∀ V, S.cut D V → ¬ S.points y ⊆ V →
    ∃ s : Finset Y, s.card ≤ K ∧
      (∀ z ∈ s, S.degree z ≤ K ∧ S.dim z < S.dim y) ∧
      ∀ x ∈ S.points y, x ∈ V → ∃ z ∈ s, x ∈ S.points z

def trace (A : Finset P) (y : Y) : Finset P :=
  A.filter (· ∈ S.points y)

@[simp] theorem mem_trace {A : Finset P} {y : Y} {x : P} :
    x ∈ S.trace A y ↔ x ∈ A ∧ x ∈ S.points y := mem_filter

/-- A fixed positive fraction on bounded supports along a subsequence. -/
def Concentrated (E : ℕ → Finset P) (r : ℕ) : Prop :=
  ∃ B : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ᶠ i in atTop, ∃ y : Y,
    S.dim y = r ∧ S.degree y ≤ B ∧ c * (E i).card ≤ (S.trace (E i) y).card

/-- Uniform fixed-degree escape. The exceptional cut can move with the index. -/
def Escapes (A : ℕ → Finset P) (y : ℕ → Y) : Prop :=
  ∀ D : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ V,
    S.cut D V → ¬ S.points (y i) ⊆ V →
      (((A i).filter (· ∈ V)).card : ℝ) < ε * (A i).card

theorem exists_concentrated (E : ℕ → Finset P) : ∃ r, S.Concentrated E r := by
  refine ⟨S.dim S.ambient, S.degree S.ambient, 1, one_pos,
    (Eventually.of_forall fun i ↦ ?_).frequently⟩
  exact ⟨S.ambient, rfl, le_rfl, by simp [trace, S.full]⟩

variable {S} {E : ℕ → Finset P} {r : ℕ}

theorem Concentrated.pos (h : S.Concentrated E r)
    (hg : Tendsto (fun i ↦ ((E i).card : ℝ)) atTop atTop) : 0 < r := by
  obtain ⟨_, c, hc, h⟩ := h
  obtain ⟨i, ⟨y, hr, _, hm⟩, hi⟩ :=
    (h.and_eventually (hg.eventually (eventually_gt_atTop (1 / c)))).exists
  by_contra! h0
  have hs : (S.trace (E i) y).card ≤ 1 := card_le_one.mpr fun _ hx _ hz ↦
    S.singleton y (Nat.eq_zero_of_le_zero (hr.trans_le h0))
      (S.mem_trace.mp hx).2 (S.mem_trace.mp hz).2
  have hlt := (div_lt_iff₀' hc).mp hi
  exact (not_le_of_gt (hlt.trans_le hm)) (by exact_mod_cast hs)

theorem minimal_small (hmin : ∀ k < r, ¬ S.Concentrated E k)
    (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ z, S.dim z < r → S.degree z ≤ K →
      ((S.trace (E i) z).card : ℝ) < δ * (E i).card := by
  have h (k : ℕ) (hk : k ∈ range r) :
      ∀ᶠ i in atTop, ¬ ∃ z, S.dim z = k ∧ S.degree z ≤ K ∧
        δ * (E i).card ≤ ((S.trace (E i) z).card : ℝ) :=
    not_frequently.mp (fun hf ↦ hmin k (mem_range.mp hk) ⟨K, δ, hδ, hf⟩)
  filter_upwards [eventually_all_finset (range r) |>.mpr h] with i hi z hz hk
  exact lt_of_not_ge fun he ↦ hi (S.dim z) (mem_range.mpr hz) ⟨z, rfl, hk, he⟩

theorem select (hdecomp : S.Decomposition)
    (hg : Tendsto (fun i ↦ ((E i).card : ℝ)) atTop atTop) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ (y : ℕ → Y) (A : ℕ → Finset P)
      (r B : ℕ) (c : ℝ), 0 < r ∧ 0 < c ∧
      (∀ i, S.dim (y i) = r ∧ S.degree (y i) ≤ B ∧
        A i = S.trace (E (u i)) (y i) ∧ c * (E (u i)).card ≤ (A i).card) ∧
      S.Escapes A y := by
  have hex := S.exists_concentrated E
  let r := Nat.find hex
  have h : S.Concentrated E r := Nat.find_spec hex
  have hr := h.pos hg
  obtain ⟨B,c,hc,h⟩ := h
  obtain ⟨u,hu,hu'⟩ := extraction_of_frequently_atTop h
  choose y hy using hu'
  refine ⟨u,hu,y,fun i ↦ S.trace (E (u i)) (y i),r,B,c,hr,hc,
    fun i ↦ ⟨(hy i).1,(hy i).2.1,rfl,(hy i).2.2⟩,?_⟩
  intro D ε hε
  obtain ⟨K,hK⟩ := hdecomp B D
  let δ : ℝ := ε * c / (K+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : (K : ℝ) * δ < ε * c := by
    calc
      _ < ((K : ℝ) + 1) * δ := by linarith
      _ = _ := by unfold δ; field_simp
  have hmin : ∀ k < r, ¬ S.Concentrated E k := fun _ hk ↦ Nat.find_min hex hk
  filter_upwards [hu.tendsto_atTop.eventually (minimal_small hmin K hδ),
    hu.tendsto_atTop.eventually (hg.eventually_gt_atTop 0)] with i hi hpos V hv hproper
  obtain ⟨s,hs,hs',hs''⟩ := hK _ (hy i).2.1 V hv hproper
  have hsub : ((S.trace (E (u i)) (y i)).filter (· ∈ V)) ⊆
      s.biUnion (S.trace (E (u i))) := by
    intro x hx
    obtain ⟨ha,hv'⟩ := mem_filter.mp hx
    obtain ⟨he,hy'⟩ := S.mem_trace.mp ha
    obtain ⟨z,hz,hz'⟩ := hs'' x hy' hv'
    exact mem_biUnion.mpr ⟨z,hz,S.mem_trace.mpr ⟨he,hz'⟩⟩
  calc
    _ ≤ (∑ z ∈ s, ((S.trace (E (u i)) z).card : ℝ)) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _z ∈ s, δ * (E (u i)).card := sum_le_sum fun z hz ↦
      (hi z ((hs' z hz).2.trans_eq (hy i).1) (hs' z hz).1).le
    _ = (s.card : ℝ) * δ * (E (u i)).card := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (K : ℝ) * δ * (E (u i)).card := by gcongr
    _ < ε * c * (E (u i)).card := mul_lt_mul_of_pos_right hδ' hpos
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hy i).2.2 hε.le

end SupportSystem
end BeyondBox.MovingSupports
