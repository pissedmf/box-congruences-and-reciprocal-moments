module

public import BeyondBox.CrossLarge.Count
public import BeyondBox.CrossLarge.Ranges

/-!
# Both large-prime losses above the determinant transition
-/

@[expose] public section

noncomputable section

open Filter Finset BeyondBox.CrossBase BeyondBox.CrossOutput OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.CrossLarge


variable {A B : ℤ} {P : ℕ} {s : Scale} {D : ℝ}

theorem square_loss (h : Cost A B s.t D) (S : Finset Entry)
    (hr : ∀ y ∈ S, Ready A B P s y) :
    ((S.filter (BigSquare A B s)).card : ℝ) ≤
      s.t * (1 + s.H^2/(s.W*s.R*s.t^5)) := by
  let Y := s.W*s.R*s.t^5
  let U := S.filter (BigSquare A B s)
  have ht := zero_lt_one.trans_le s.start
  have hY : 0 < Y := mul_pos (mul_pos (W_pos s) (R_pos s)) (pow_pos ht _)
  have hu : ∀ y ∈ U, Ready A B P s y := fun y hy => hr y (mem_filter.mp hy).1
  have hc : ∀ y ∈ U, content y = 1 := fun _ hy => (mem_filter.mp hy).2.1
  have hh := charged_box h (L := 1) le_rfl hY U hu (fun _ => 1)
    (fun y hy => ⟨1, one_dvd _, hc y hy⟩) (fun y hy => by rw [hc y hy, Nat.cast_one])
    (fun y hy => part_large (hu y hy) (mem_filter.mp hy).2)
  rw [div_one, mul_pow, mul_div_assoc] at hh
  have hd := zero_lt_one.trans_le h.one
  have hu' : 1 + C A B ^ 2 * (s.H ^ 2 / Y) ≤ 4 * C A B ^ 2 * (1 + s.H ^ 2 / Y) := by
    rw [mul_add, mul_one, mul_assoc]
    exact add_le_add (by linarith [one_le_pow₀ (C_one A B) (n := 2)])
      (by have hh' := mul_nonneg (sq_nonneg (C A B)) (div_nonneg (sq_nonneg s.H) hY.le)
          linarith only [hh'])
  refine hh.trans ((mul_le_mul_of_nonneg_left hu' (by positivity)).trans ?_)
  rw [← mul_assoc, mul_comm (D^3)]
  exact mul_le_mul_of_nonneg_right h.total (by positivity)

theorem common_loss (h : Cost A B s.t D) (S : Finset Entry)
    (hr : ∀ y ∈ S, Ready A B P s y) :
    ((S.filter (BigCommon s)).card : ℝ) ≤
      s.t * (s.H/s.t^300 + s.H^2/(s.t^540*s.R)) := by
  let L := s.t ^ 270
  let N := s.H/s.t^300
  let n := ⌊C A B * N⌋₊
  let T := fun e i => S.filter (Stratum L e i)
  let U := fun e => (range n).biUnion (T e)
  have ht := zero_lt_one.trans_le s.start
  have hH := H_pos s
  have hN : 0 < N := div_pos hH (pow_pos ht _)
  have hd := zero_lt_one.trans_le h.one
  have hL : 1 ≤ L := one_le_pow₀ s.start
  have hR := R_pos s
  have cov : ∀ y ∈ S.filter (BigCommon s), ∃ e ∈ univ, y ∈ U e := by
    intro y hy
    obtain ⟨hy', hj⟩ := mem_filter.mp hy
    have he := hr y hy'
    have hn : content y ≤ n := Nat.le_floor (content_upper he)
    obtain ⟨e,i,hi,hi'⟩ := common_stratum (content_pos he) hn hj
    exact ⟨e,mem_univ e,mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hy',hi'⟩⟩⟩
  have bd (e : Bool) (_ : e ∈ univ) :
      ((U e).card:ℝ) ≤ 2*C A B^2*D^3*(N + s.H^2/(L^2*s.R)) := by
    have hn : (n:ℝ) ≤ C A B * N := Nat.floor_le (mul_nonneg (C_pos A B).le hN.le)
    refine (cover_bound (U e) (range n) (T e) (fun _ hy => mem_biUnion.mp hy)).trans ?_
    apply sum_boxes e (T e) hL (by positivity) (C_one A B) hR hn
    intro i _
    have he : ∀ y ∈ T e i, Ready A B P s y := fun y hy => hr y (mem_filter.mp hy).1
    exact charged_box h (weight_ge hL e i) hR (T e i) he (multiplier L e i)
      (fun _ hy => (mem_filter.mp hy).2.2) (fun _ hy => (mem_filter.mp hy).2.1)
      (fun y hy => part_lower (he y hy))
  refine (cover_bound (S.filter (BigCommon s)) univ U cov).trans ((sum_le_sum bd).trans ?_)
  rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat, ← mul_assoc,
    show 2 * (2*C A B^2*D^3) = 4*C A B^2*D^3 by ring, show L^2 = s.t^540 by
      unfold L; rw [← pow_mul]]
  exact mul_le_mul_of_nonneg_right h.total (by positivity)

/-- Uniform in the auxiliary primorial and in every finite set of valid entries. -/
theorem losses (hd : 4*A^3 + 27*B^2 ≠ 0) (M : TwistLong.Presentation A B)
    (v : TruncatedHeightInequality) :
    ∀ᶠ t : ℝ in atTop, ∀ s : Scale, s.t = t → ∀ (P : ℕ) (S : Finset Entry),
      (∀ y ∈ S, Valid A B (K A B) P s y) →
      ((S.filter (BigSquare A B s)).card : ℝ) ≤
        s.t * (1 + (s.t^1000)^2/(s.W*s.R*s.t^5)) ∧
      ((S.filter (BigCommon s)).card : ℝ) ≤
        s.t * (s.t^1000/s.t^300 + (s.t^1000)^2/(s.t^540*s.R)) := by
  filter_upwards [cost_eventually hd M v] with t ht
  intro s hs P S hr
  subst t
  obtain ⟨D,h⟩ := ht
  exact ⟨square_loss h S hr, common_loss h S hr⟩

end BeyondBox.CrossLarge
