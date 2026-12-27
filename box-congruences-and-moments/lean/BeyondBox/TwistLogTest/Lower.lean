module

public import BeyondBox.TwistLogTest.Interpolation
public import BeyondBox.TwistLogTest.Determinant
public import BeyondBox.TwistLogTest.Powers
public import BeyondBox.TwistLogTest.Collisions
public import BeyondBox.TwistLogTest.Mesh
public import BeyondBox.TwistLogTest.Geometry
public import BeyondBox.TwistAsymptotic.Limits

/-!
# Independent lower bound for positive congruent-number twists
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped Classical

namespace BeyondBox.TwistLogTest

lemma sample_eligible {W y n : ℕ} {α K : ℝ} {s : Seed} {h : Height}
    (hh : LeBoudecHeight h K) (hy : 1 < y) (hn : 40 ≤ n)
    (ha : 0 < α) (hna : 1 ≤ n*α) (hK : K ≤ Real.log y)
    (hs : Controlled W (y^(4*n)) s) (hb : (vector s).1 ≤ (y^(n+2))^4) :
    eligible h α (twist s) := by
  have he := rational_point hs.dir hs.relation
  have hcone := hs.dir.cone
  have hcmp := hh _ hs.squarefree _ _ hs.dir.den (by omega) hs.dir.cop _ he
  exact ⟨hs.squarefree,_,_,he,moving_threshold hy hn ha hna hK hs.low hb hs.lower hcmp⟩

lemma count_samples {W n y C : ℕ} {α K X : ℝ} {h : Height}
    (hW : SmallMod W) (hr : RangeOK W y n) (hc : C ≤ y)
    (hs : SalbergerSplit C) (hh : LeBoudecHeight h K)
    (ha : 0 < α) (hna : 1 ≤ n*α) (hK : K ≤ Real.log y)
    (hx : (cutoff W n y:ℝ) ≤ X) :
    (y:ℝ)^(4*n*2)/16 * (Real.log (y+1 : ℕ)/(2*W))^4 ≤ count h α X + (y:ℝ)^(4*n*2) := by
  let U := y^(4*n)
  let S := samples W U (W*y)
  have hy : 0 < y := by have := hr.greater; omega
  have hu : 0 < U := pow_pos hy _
  have hctrl {z} (hz : z ∈ S) : Controlled W U z := control hW hu hz
  have hmax {z} (hz : z ∈ S) : (vector z).1 ≤ (y^(n+2))^4 :=
    (hctrl hz).high.trans (hr.max_height (sample_mem hz).1.bound)
  have herror : (collisions S twist).card ≤ U^2 := by
    refine (collisions_bound (S := S) hs (pow_pos hy (n+2)) vector_inj
      (M := y^8) ?_ ?_).trans (hr.error hc)
    · intro z hz
      exact ⟨(sample_mem hz).1.pos,hr.max_modulus (sample_mem hz).1.bound⟩
    · intro z hz
      exact ⟨(hctrl hz).dir,hmax hz,(hctrl hz).relation⟩
  have hsub : S.image twist ⊆ twists h α X := by
    intro d hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    have ht := hctrl hz
    have hfit := sample_eligible hh hr.greater hr.power ha hna hK ht (hmax hz)
    have hhi : twist z ≤ ⌊X⌋₊ := Nat.le_floor ((Nat.cast_le.mpr ht.upper).trans hx)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero ht.squarefree.ne_zero,hhi⟩,hfit⟩
  have hv := (card_le_image_add_collisions S twist).trans
    (Nat.add_le_add (card_le_card hsub) herror)
  have hq : (S.card:ℝ) ≤ count h α X + (U:ℝ)^2 := by unfold count; exact_mod_cast hv
  have hmain := (samples_lower hW y hr.width).trans hq
  simpa only [U,Nat.cast_pow,pow_mul] using hmain

/-- Specialization of the geometric estimate. The normalization of the
four branch points and the exclusion of lines are proved in this library. -/
theorem specialize_salberger (hs : ∃ K, 0 < K ∧ SalbergerQuartic K) :
    ∃ C, SalbergerSplit C := by
  obtain ⟨K,hK,hq⟩ := hs
  refine ⟨⌈K*(16^4+1)⌉₊, ?_⟩
  intro B m n hb hm hn S h
  refine quartic_count hK hq hb hm hn S fun z hz => ?_
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,hw,he⟩ := h z hz
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,hw.1,hw.2.2.1⟩
  have he' := congrArg (fun x : ℕ => (x:ℂ)) he
  simp only [quartic,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_sub h2.le,
    Nat.cast_sub h6.le] at he'
  exact he'

/-- The moving-threshold count for the split cubic dominates
the fourth power of the logarithm. The two inputs are the classical
height comparison and the determinant estimate off the lines. -/
theorem split_lower {h : Height} {α : ℝ} (ha : 0 < α)
    (hh : ∃ K, LeBoudecHeight h K) (hs : ∃ K, 0 < K ∧ SalbergerQuartic K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      c * (Real.sqrt X * Real.log X ^ 4) ≤ count h α X := by
  obtain ⟨K,hK⟩ := hh
  obtain ⟨C,hC⟩ := specialize_salberger hs
  obtain ⟨W,hW⟩ := exists_smallMod
  obtain ⟨k,hk⟩ := exists_nat_gt (1/α)
  let n := 40 + k
  have hn : 40 ≤ n := Nat.le_add_right _ _
  have hna : 1 ≤ n*α := (div_le_iff₀ ha).mp
    (hk.le.trans (Nat.cast_le.mpr (show k ≤ n by unfold n; omega)))
  obtain ⟨Y1,hY1⟩ := exists_nat_gt (Real.exp K)
  obtain ⟨Y2,hY2⟩ := exists_nat_gt (Real.exp (6*W))
  let Y := 104000000 + 32*W + C + Y1 + Y2
  have hY : 0 < Y := by unfold Y; omega
  have hA := interpolationCost_pos hW.pos n
  refine ⟨1/(32*interpolationCost W n),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (cutoff W n Y : ℝ),eventually_ge_atTop (1:ℝ)]
    with X hX hX1
  obtain ⟨y,hy,hx,hu⟩ := cutoff_bracket hW.pos hn hY hX
  unfold Y at hy
  have hr : RangeOK W y n := ⟨by omega,by omega,hn⟩
  have hk' : K ≤ Real.log y := by
    rw [← Real.log_exp K]
    exact Real.log_le_log (Real.exp_pos _) (hY1.le.trans
      (Nat.cast_le.mpr (show Y1 ≤ y by omega)))
  have hw' : 6*(W:ℝ) ≤ Real.log y := by
    rw [← Real.log_exp (6*W)]
    exact Real.log_le_log (Real.exp_pos _) (hY2.le.trans
      (Nat.cast_le.mpr (show Y2 ≤ y by omega)))
  exact transfer hW.pos (by omega) (by omega) hX1 hu hw'
    (count_samples hW hr (by omega : C ≤ y) hC hK ha hna hk' hx)

/-- The normalization in Petit v3, Conjecture 1 and Theorem 1,
has divergent ratio on this split example. -/
theorem split_diverges {h : Height} {α : ℝ} (ha : 0 < α)
    (hh : ∃ K, LeBoudecHeight h K) (hs : ∃ K, 0 < K ∧ SalbergerQuartic K) :
    Tendsto (fun X => count h α X / (Real.sqrt X * Real.log X ^ 3)) atTop atTop := by
  obtain ⟨c,hc,hlo⟩ := split_lower ha hh hs
  exact TwistAsymptotic.extra_log_diverges (N := count h α) (n := 3) hc hlo

theorem no_finite_limit {h : Height} {α : ℝ} (ha : 0 < α)
    (hh : ∃ K, LeBoudecHeight h K) (hs : ∃ K, 0 < K ∧ SalbergerQuartic K) (c : ℝ) :
    ¬Tendsto (fun X => count h α X / (Real.sqrt X * Real.log X ^ 3)) atTop (𝓝 c) := by
  intro hlim
  have hh' := (split_diverges ha hh hs).eventually_ge_atTop (c+1)
  obtain ⟨_,h1,h2⟩ := (hh'.and ((tendsto_order.mp hlim).2 (c+1) (by linarith))).exists
  exact h2.not_ge h1

end BeyondBox.TwistLogTest
