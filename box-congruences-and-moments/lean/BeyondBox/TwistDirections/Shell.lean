module
public import BeyondBox.TwistDirections.Spacing



/-!
# Summing the angular bounds uniformly up to the critical exponent
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistDirections

variable {V : Type*} {s : Finset V} {height : V → ℝ} {C x m U R : ℝ}

def annulus (s : Finset V) (height : V → ℝ) (H : ℝ) :=
  s.filter fun v => H ≤ height v ∧ height v < 2*H

def farSet (s : Finset V) (height : V → ℝ) (A : ℝ) :=
  s.filter fun v => A ≤ height v

/-- Inputs for a fixed root and both vector signs. Here x denotes the square root
of the bound on the twist, and U is the real dilation. -/
structure ArcBound (s : Finset V) (height : V → ℝ) (C x m U : ℝ) : Prop where
  one : 1 ≤ C
  xpos : 0 < x
  mpos : 0 < m
  upos : 0 < U
  scale : U^2 = x*m
  admissible : s.Nonempty → m ≤ C^2 * x
  upper : ∀ v ∈ s, height v ≤ C*x
  ball : ((s.filter fun v => height v < U).card : ℝ) ≤ C * (1 + x/m)
  arcs : ∀ H : ℝ, U ≤ H →
    ((annulus s height H).card : ℝ) ≤ C * (1 + U^4 / (m^2*H^2))

private theorem dyadic_cover {A B : ℝ} (ha : 0 < A) (h : ∀ v ∈ s, height v ≤ B) :
    farSet s height A ⊆ (range ⌊B/A⌋₊).biUnion (fun i => annulus s height (A*2^i)) := by
  intro v hv
  obtain ⟨hs, hlow⟩ := mem_filter.mp hv
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near ((one_le_div ha).mpr hlow)
    (show (1:ℝ) < 2 by norm_num)
  have hiB : (i:ℝ)+1 ≤ B/A := by
    have h1 : (i:ℝ)+1 ≤ 2^i := by exact_mod_cast Nat.succ_le_of_lt i.lt_two_pow_self
    exact h1.trans (hi.trans (div_le_div_of_nonneg_right (h v hs) ha.le))
  have hiN : i+1 ≤ ⌊B/A⌋₊ := Nat.le_floor (by push_cast; exact hiB)
  apply mem_biUnion.mpr
  refine ⟨i, mem_range.mpr hiN, mem_filter.mpr ⟨hs, ?_, ?_⟩⟩
  · rw [mul_comm]
    exact (le_div_iff₀ ha).mp hi
  · rw [div_lt_iff₀ ha, pow_succ] at hi'
    linarith

private theorem shell_sum (hC : 0 ≤ C) (_hU : 0 < U) (hm : 0 < m)
    (hR : 1 ≤ R) (hx : 0 < x) (hsq : U^2 = x*m) (N : ℕ) :
    (∑ i ∈ range N, C * (1 + U^4 / (m^2*(R*U*2^i)^2))) ≤
      C * ((N:ℝ) + (x/m/R)*2) := by
  have hR0 : 0 < R := by linarith
  have he (i : ℕ) : U^4 / (m^2*(R*U*2^i)^2) = (x/m/R^2) * ((1:ℝ)/4)^i := by
    rw [div_pow, one_pow, show (4:ℝ)^i = ((2:ℝ)^i)^2 by
      rw [← pow_mul, mul_comm i 2, pow_mul]; norm_num]
    field_simp
    nlinarith [hsq]
  have hg : (∑ i ∈ range N, ((1:ℝ)/4)^i) ≤ 2 := by
    apply le_trans _ (sum_geometric_two_le N)
    exact sum_le_sum fun i _ => pow_le_pow_left₀ (by norm_num) (by norm_num) _
  simp_rw [he]
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hC
  apply add_le_add le_rfl
  exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) hR0 (by nlinarith))
    hg (sum_nonneg fun _ _ => by positivity) (by positivity)

/-- A direct shell count. The number of occupied scales is at most Cx/(RU).
This already controls the additive one per annulus and avoids a logarithmic loss. -/
theorem ArcBound.far (H : ArcBound s height C x m U) (hR : 1 ≤ R) :
    ((farSet s height (R*U)).card : ℝ) ≤ C*(C^2+2) * (x/m/R) := by
  have hc := H.one
  have hc0 : 0 < C := by linarith
  have hx := H.xpos
  have hm := H.mpos
  have hu := H.upos
  have hr : 0 < R := by linarith
  by_cases hs : s.Nonempty
  · have hmu : m ≤ C*U := by
      have he := mul_le_mul_of_nonneg_right (H.admissible hs) hm.le
      nlinarith [congrArg (C^2 * ·) H.scale, mul_pos hc0 hu]
    have hb : C*x/(R*U) ≤ C^2 * (x/m/R) := by
      field_simp
      nlinarith
    let N := ⌊C*x/(R*U)⌋₊
    have hn : (N:ℝ) ≤ C^2 * (x/m/R) := (Nat.floor_le (by positivity)).trans hb
    have hk := (card_le_card (dyadic_cover (mul_pos hr hu) H.upper)).trans card_biUnion_le
    have hh : ((farSet s height (R*U)).card : ℝ) ≤
        ∑ i ∈ range N, ((annulus s height (R*U*2^i)).card : ℝ) := by exact_mod_cast hk
    refine hh.trans ((sum_le_sum (fun i _ => H.arcs _ ?_)).trans
      ((shell_sum hc0.le hu hm hR hx H.scale N).trans ?_))
    · exact (le_mul_of_one_le_left hu.le hR).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    · linarith [mul_le_mul_of_nonneg_left hn hc0.le]
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp only [farSet, filter_empty, card_empty, Nat.cast_zero]
    positivity

theorem ArcBound.total (H : ArcBound s height C x m U) :
    (s.card : ℝ) ≤ 2 * C*(C^2+2) * (x/m) := by
  have hc := H.one
  have hc0 : 0 < C := by linarith
  have hx := H.xpos
  have hm := H.mpos
  by_cases hs : s.Nonempty
  · have h1 : 1 ≤ C^2 * (x/m) := by
      rw [← mul_div_assoc, le_div_iff₀ hm, one_mul]
      exact H.admissible hs
    have h2 := H.far (R := 1) le_rfl
    rw [one_mul, div_one] at h2
    have he : ((s.filter fun v => height v < U).card : ℝ) +
        ((farSet s height U).card : ℝ) = s.card := by
      unfold farSet
      exact_mod_cast (show (s.filter fun v => height v < U).card +
        (s.filter fun v => U ≤ height v).card = s.card by
          simpa only [not_lt] using card_filter_add_card_filter_not (s := s)
            (fun v => height v < U))
    linarith [H.ball, mul_le_mul_of_nonneg_left h1 hc0.le, show 0 ≤ C * (x/m) by positivity]
  · rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero]
    positivity

end BeyondBox.TwistDirections

/-!
# Summing the geometric estimates over a profile
-/

open Finset
open scoped Classical

namespace BeyondBox.TwistDirections

variable {V : Type*} {s : Finset V} {height : V → ℝ} {C x m U R b : ℝ}

def archCost (C : ℝ) := 2 * C * (C^2+2)

/-- The roots assigned to one profile at a fixed square modulus. -/
structure Packing (s : Finset V) (height : V → ℝ) (C x m U b : ℝ) where
  roots : Finset ℕ
  tag : V → ℕ
  weight : b = (roots.card:ℝ) / m
  valid : ∀ y ∈ s, tag y ∈ roots
  bound : ∀ j ∈ roots, ArcBound (s.filter fun y => tag y = j) height C x m U

theorem Packing.total (D : Packing s height C x m U b) :
    (s.card:ℝ) ≤ archCost C * x * b := by
  have he : s.card = ∑ j ∈ D.roots, (s.filter fun y => D.tag y = j).card :=
    card_eq_sum_card_fiberwise D.valid
  rw [he, Nat.cast_sum]
  conv_rhs => rw [D.weight]
  refine (sum_le_sum (fun i hi => (D.bound i hi).total)).trans ?_
  rw [sum_const, nsmul_eq_mul, archCost]
  exact le_of_eq (by ring)

theorem Packing.far (D : Packing s height C x m U b) (hR : 1 ≤ R) :
    ((farSet s height (R*U)).card:ℝ) ≤ C*(C^2+2) * x * b / R := by
  have he : (farSet s height (R*U)).card =
      ∑ j ∈ D.roots, ((farSet s height (R*U)).filter fun y => D.tag y = j).card :=
    card_eq_sum_card_fiberwise (fun y hy => D.valid y (mem_filter.mp hy).1)
  have he' (j : ℕ) : (farSet s height (R*U)).filter (fun y => D.tag y = j) =
      farSet (s.filter fun y => D.tag y = j) height (R*U) := by
    ext y
    simp [farSet, and_right_comm]
  rw [he, Nat.cast_sum]
  conv_rhs => rw [D.weight]
  simp_rw [he']
  refine (sum_le_sum (fun i hi => (D.bound i hi).far hR)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

end BeyondBox.TwistDirections
