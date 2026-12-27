module

public import BeyondBox.StructuredEnergy.Mixed
public import BeyondBox.StructuredEnergy.Expansion
public import BeyondBox.ExpansionReduction.Rows
public import BeyondBox.ExpansionReduction.Scale

/-!
# The one-structured-input expansion under the two distinct estimates
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

open scoped Polynomial.Bivariate

open BeyondBox.ExpansionReduction

variable {p n d k : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
  {F : (ZMod p)[X][Y]} {M J ε : ℝ}

def oneCost (d M J : ℝ) := (1 + 3*d^2 + d^4 + d + d*(1+2*d^3)) + d*M + d^6*J

private theorem cost_scale {d M J T : ℝ} (hd : 0 ≤ d) (ht : 1 ≤ T) :
    oneCost d (M*T) (J*T) ≤ oneCost d M J * T := by
  have h := le_mul_of_one_le_right
    (show 0 ≤ 1 + 3*d^2 + d^4 + d + d*(1+2*d^3) by positivity) ht
  unfold oneCost
  linarith

private theorem rare_cost {n e d R E : ℝ} (he : 0 ≤ e) (hed : e ≤ d) (hE : 0 ≤ E) :
    (d^2 + 2*d*e + d^3*e + d*(1+R+2*d^3))*n^2 ≤ oneCost d R E * n^2 := by
  have hd := he.trans hed
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg n)
  unfold oneCost
  linarith [mul_le_mul_of_nonneg_left hed hd,
    mul_le_mul_of_nonneg_left hed (show 0 ≤ d^3 by positivity),
    show 0 ≤ d^6 * E by positivity]

private theorem mixed_cost {n e d R E : ℝ} (he : 0 ≤ e) (hed : e ≤ d) (hE : 0 ≤ E) :
    (d^2 + 2*d*e + e + d*(1+R+2*d^3))*n^2 +
      e*((d*e)^2*e*(E*n^2)) ≤ oneCost d R E * n^2 := by
  have hd := he.trans hed
  calc
    _ ≤ (d^2 + 2*d*d + d + d*(1+R+2*d^3))*n^2 +
        d*((d*d)^2*d*(E*n^2)) := by gcongr
    _ ≤ _ := by
      unfold oneCost
      linarith [show 0 ≤ (1 + d^4) * n^2 by positivity]

private theorem regular_nonzero {K : Type*} [Field K] {G : K[X][Y]} {T : Finset K}
    {x : K} (hx : x ∈ good G T) : G.leadingCoeff.eval x ≠ 0 := (mem_filter.mp hx).2

theorem one_energy (h : BoxDeg F d) (he : 0 < F.natDegree) (hp : d < p)
    (hn : ¬ ShiftForm F) (ha : A.card = n) (hb : B.card = n)
    (hM : 0 ≤ M) (hJ : 0 ≤ J) (pc : PlaneEstimate p d A A M)
    (hm : Mixed (diff A) n (J * (n:ℝ)^2)) :
    ((outputs A B (value F)).card : ℝ) ≤ oneCost d M J * (n:ℝ)^2 := by
  have hd : (F.natDegree:ℝ) ≤ d := by exact_mod_cast h.1
  have hR : 0 ≤ (d:ℝ)*(1+M+2*d^3) := by positivity
  have hr : Regular A B (good F B) (value F) d F.natDegree := good_regular h he
  rcases F.leadingCoeff.natDegree.eq_zero_or_pos with hz | hz
  · have hc := good_rare (B := B) h he hp hM pc hz hn
    rw [hb] at hc
    apply (constant_rows hr ha.le hb.le hR hc).trans
    rw [Nat.cast_pow]
    exact rare_cost (by positivity) hd hJ
  · have hd' : F.leadingCoeff.natDegree ≤ d := (coeff_degree _ _).trans h.2
    exact (variable_mixed hr ha.le hb.le hR he hz hd'
      (fun _ hy => regular_nonzero hy)
      (fun _ hy _ hz' => good_cover h he hp hM pc hy hz') hm).trans
      (mixed_cost (by positivity) hd hJ)

theorem one_scaled (h : BoxDeg F d) (he : 0 < F.natDegree)
    (hn : ¬ ShiftForm F) (ha : A.card = n) (hb : B.card = n) (hs : Small A k)
    (hε : 0 < ε) (hM : 0 < M) (hJ : 0 < J) (pc : Rectangles d k ε M)
    (hm : Mixed (diff A) n (J * (n:ℝ)^ε * ((n:ℝ)^2 + (n:ℝ)^4 / p))) :
    ((outputs A B (value F)).card : ℝ) ≤
      oneCost d M J * (n:ℝ)^ε * (n:ℝ)^2 * (1 + (n:ℝ)^2/p) := by
  have hN := (card_pos.mpr hs.1).trans_eq ha
  let T := ExpansionReduction.scale p n ε
  have ht : 1 ≤ T := scale_ge hN hε p
  have ht' : 0 ≤ T := zero_le_one.trans ht
  have hk : k ≤ budget k := by unfold budget; omega
  have hb' : A.card ≤ budget k * n :=
    ha.le.trans (Nat.le_mul_of_pos_left _ (by unfold budget; omega))
  calc
    _ ≤ oneCost d (M*T) (J*T) * (n:ℝ)^2 := by
      by_cases hp : d < p
      · have hpc := pc p n A A (hs.mono hk) (hs.mono hk) hb' ha
        apply one_energy h he hp hn ha hb (by positivity) (by positivity) hpc
        rw [show J*T*(n:ℝ)^2 =
          J * (n:ℝ)^ε * ((n:ℝ)^2 + (n:ℝ)^4/p) by unfold T ExpansionReduction.scale; ring]
        exact hm
      · have hc : n ≤ d := by
          have hc := card_le_univ A
          rw [ZMod.card,ha] at hc
          omega
        have hz : (outputs A B (value F)).card ≤ (n*n)*(n*n) := by
          unfold outputs collisions
          apply (card_filter_le _ _).trans
          rw [card_product,card_product,ha,hb]
        have hle : (n:ℝ)^2 ≤ (d:ℝ)^2 := by gcongr
        have hcost : (d:ℝ)^2 ≤ oneCost d (M*T) (J*T) := by
          unfold oneCost
          linarith [show 0 ≤ 1 + 2*(d:ℝ)^2 + d^4 + d + d*(1+2*d^3) +
            d*(M*T) + d^6*(J*T) by positivity]
        apply (Nat.cast_le (α := ℝ)).mpr hz |>.trans
        push_cast
        rw [← sq (n:ℝ)]
        exact mul_le_mul_of_nonneg_right (hle.trans hcost) (sq_nonneg _)
    _ ≤ oneCost d M J * T * (n:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (cost_scale (by positivity) ht) (sq_nonneg _)
    _ = _ := by unfold T ExpansionReduction.scale; ring

/-- Uniform expansion, conditional on the projected-curve estimate and
the displayed mixed estimate for this particular first input. -/
theorem one_structured (pc : PlaneInput) (d k : ℕ) (hε : 0 < ε) (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p n : ℕ) [Fact p.Prime] (A B : Finset (ZMod p))
      (F : (ZMod p)[X][Y]), BoxDeg F d → 0 < F.natDegree → ¬ ShiftForm F →
      A.card = n → B.card = n → Small A k →
      Mixed (diff A) n (J * (n:ℝ)^ε * ((n:ℝ)^2 + (n:ℝ)^4/p)) →
      ((outputs A B (value F)).card : ℝ) ≤ C*(n:ℝ)^ε*((n:ℝ)^2+(n:ℝ)^4/p) ∧
      min ((n:ℝ)^2) p / (2*(C*(n:ℝ)^ε)) ≤
        (((A ×ˢ B).image fun w => value F w.1 w.2).card:ℝ) := by
  obtain ⟨M,hM,hpc⟩ := rectangles_of_plane pc d k hε
  have hC : 0 < oneCost d M J := by unfold oneCost; positivity
  refine ⟨oneCost d M J,hC,?_⟩
  intro p n hp A B F h he hn ha hb hs hm
  have ho := one_scaled h he hn ha hb hs hε hM hJ hpc hm
  have hN := (card_pos.mpr hs.1).trans_eq ha
  exact ⟨ho.trans_eq (by ring), image_lower ha hb hN (Fact.out : p.Prime).pos (by positivity) ho⟩

end BeyondBox.StructuredEnergy
