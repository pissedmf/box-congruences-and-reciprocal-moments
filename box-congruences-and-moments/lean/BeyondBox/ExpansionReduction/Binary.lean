module

public import BeyondBox.ExpansionReduction.Rows
public import BeyondBox.ExpansionReduction.Product
public import BeyondBox.ExpansionReduction.Scale
public import BeyondBox.StructuredEnergy.Rows
public import BeyondBox.StructuredEnergy.Expansion

/-!
# Binary expansion from the plane estimate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

open scoped Pointwise
open BeyondBox.StructuredEnergy

variable {p d n k : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
variable {F : (ZMod p)[X][Y]} {ε M : ℝ}

/-- A uniform bound for the energy constant in either leading-coefficient case. -/
def cost (d k M : ℝ) : ℝ := 1 + d^2 + 2*d*d + d^3*d + d + d*(1+M+2*d^3) +
    d*(k^2*(d*(M+2*d^3)))

lemma cost_positive (d k : ℕ) (hM : 0 < M) : 0 < cost d k M := by
  unfold cost
  positivity

private lemma cost_scale {d k T : ℝ} (hd : 0 ≤ d) (_hk : 0 ≤ k) (M : ℝ)
    (ht : 1 ≤ T) : cost d k (M*T) ≤ cost d k M*T := by
  have hh : cost d k (M*T) = cost d k M*T - cost d k 0*(T-1) := by
    unfold cost
    ring
  rw [hh]
  exact sub_le_self _ (mul_nonneg (by unfold cost; positivity) (sub_nonneg.mpr ht))

private lemma constant_cost {d e k n R : ℝ} (hd : 0 ≤ d) (_hk : 0 ≤ k)
    (he : e ≤ d) (hr : 0 ≤ R) :
    (d^2 + 2*d*e + d^3*e + d*(1+R+2*d^3))*n^2 ≤ cost d k R*n^2 := by
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg n)
  have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*d by positivity)
  have h2 := mul_le_mul_of_nonneg_left he (show 0 ≤ d^3 by positivity)
  have h3 : 0 ≤ d*(k^2*(d*(R+2*d^3))) := by positivity
  unfold cost
  linarith

private lemma variable_cost {d e k n R Z : ℝ} (hd : 0 ≤ d) (_hk : 0 ≤ k)
    (he : e ≤ d) (he' : 0 ≤ e) (hr : 0 ≤ R) (hz : Z ≤ k^2*n*n*(d*(R+2*d^3))) :
    (d^2 + 2*d*e + e + d*(1+R+2*d^3))*n^2 + e*Z ≤ cost d k R*n^2 := by
  have h1 : e*Z ≤ d*(k^2*n*n*(d*(R+2*d^3))) :=
    (mul_le_mul_of_nonneg_left hz he').trans (mul_le_mul_of_nonneg_right he
      (by rw [mul_assoc (k^2), ← sq]; positivity))
  have h2 : d^2 + 2*d*e + e + d*(1+R+2*d^3) ≤
      1 + d^2 + 2*d*d + d^3*d + d + d*(1+R+2*d^3) := by
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*d by positivity),
      show 0 ≤ d^3*d by positivity]
  exact (add_le_add (mul_le_mul_of_nonneg_right h2 (sq_nonneg n)) h1).trans_eq
    (by unfold cost; ring)

lemma row_energy (h : BoxDeg F d) (he : 0 < F.natDegree) (hp : d < p)
    (hn : ¬ ShiftForm F) (ha : A.card = n) (hb : B.card = n)
    (ha' : Small A k) (hb' : Small B k) (hM : 0 < M) (hε : 0 < ε)
    (pc : Rectangles d k ε M) :
    ((outputs A B (value F)).card:ℝ) ≤ cost d k M * (n:ℝ)^ε * (n:ℝ)^2 *
      (1 + (n:ℝ)^2/p) := by
  have hpos := scale_ge ((card_pos.mpr ha'.1).trans_eq ha) hε p
  let R := M * scale p n ε
  have hR : 0 ≤ R := mul_nonneg hM.le (zero_le_one.trans hpos)
  have hbgt : k ≤ budget k := by unfold budget; omega
  have hd : (F.natDegree:ℝ) ≤ d := by exact_mod_cast h.1
  have hD := ha'.difference_card
  rw [ha] at hD
  have pc₁ : PlaneEstimate p d A A R := pc p n A A (ha'.mono hbgt) (ha'.mono hbgt)
    (ha.le.trans (Nat.le_mul_of_pos_left _ (by unfold budget; omega))) ha
  have pc₂ : PlaneEstimate p d (A-A) B R := pc p n (A-A) B ha'.difference (hb'.mono hbgt)
    (hD.trans (Nat.mul_le_mul_right _ (by unfold budget; omega))) hb
  have hL : 0 ≤ (d:ℝ)*(1+R+2*d^3) := by positivity
  have hr : StructuredEnergy.Regular A B (good F B) (value F) d F.natDegree :=
    good_regular h he
  calc
    _ ≤ cost d k R * (n:ℝ)^2 := by
      rcases F.leadingCoeff.natDegree.eq_zero_or_pos with hz|hz
      · have hh := good_rare (B := B) h he hp hR pc₁ hz hn
        rw [hb] at hh
        refine (constant_rows hr ha.le hb.le hL hh).trans ?_
        rw [Nat.cast_pow]
        exact constant_cost (by positivity) (by positivity) hd hR
      · have hh := product_energy h he hz hR pc₂
        rw [hb] at hh
        have hD' : ((A-A).card:ℝ) ≤ (k:ℝ)^2*n := by exact_mod_cast hD
        refine (variable_rows (L := fun y => F.leadingCoeff.eval y) hr ha.le hb.le hL
          (fun _ hy _ hz' => good_cover h he hp hR pc₁ hy hz')).trans
          (variable_cost (by positivity) (by positivity) hd (by positivity) hR
            (hh.trans ?_))
        gcongr
    _ ≤ cost d k M * scale p n ε * (n:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (cost_scale (by positivity) (by positivity) M hpos)
        (by positivity)
    _ = _ := by unfold scale; ring

def binaryImage (F : (ZMod p)[X][Y]) (A B : Finset (ZMod p)) :=
  (A ×ˢ B).image fun w => value F w.1 w.2

theorem row_expansion (h : BoxDeg F d) (he : 0 < F.natDegree) (hp : d < p)
    (hn : ¬ ShiftForm F) (ha : A.card = n) (hb : B.card = n)
    (ha' : Small A k) (hb' : Small B k) (hM : 0 < M) (hε : 0 < ε)
    (pc : Rectangles d k ε M) :
    min ((n:ℝ)^2) p / (2*(cost d k M*(n:ℝ)^ε)) ≤ (binaryImage F A B).card := by
  have hN := (card_pos.mpr ha'.1).trans_eq ha
  have hC := cost_positive d k hM
  exact image_lower ha hb hN (Fact.out : p.Prime).pos (by positivity)
    (row_energy h he hp hn ha hb ha' hb' hM hε pc)

end BeyondBox.ExpansionReduction
