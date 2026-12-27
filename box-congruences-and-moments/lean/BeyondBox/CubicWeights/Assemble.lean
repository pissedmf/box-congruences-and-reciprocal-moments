module

public import BeyondBox.CubicWeights.Rectangle
public import BeyondBox.CubicWeights.Products
public import BeyondBox.SquareAssembly.Spectrum

/-!
# A common constant and all individual weight data for the box model
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicWeights

open CubicFourier SquareSieve

variable {p q t m d : ℕ} {r H κ l M : ℝ} {hard : Bool}

def shortCost (r : ℝ) := budget (cost (cost (8/r)))

structure Adequate (r M : ℝ) : Prop where
  size : 36 ≤ M
  main : 516 / r ≤ M
  vertical : 4 * budget (8/r) ≤ M
  period : 2 * shortCost r ≤ M
  square : 16 * (4 * shortCost r)^2 ≤ M

theorem adequate (r D : ℝ) : ∃ M : ℝ, D ≤ M ∧ Adequate r M := by
  let M := max D (max 36 (max (516/r) (max (4 * budget (8/r))
    (max (2 * shortCost r) (16 * (4 * shortCost r)^2)))))
  exact ⟨M,le_max_left _ _,⟨(le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))),
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))⟩⟩

theorem period_width (h : Regime H M l m) (hp : Grid.InBand H p) :
    (p : ℝ) ≤ H / m := by
  have hH : 0 < H := by linarith [h.one]
  exact hp.2.2.trans ((mul_le_mul (by norm_num : (2 : ℝ) ≤ 4)
    (Real.rpow_le_rpow_of_exponent_le h.one (by norm_num : (3/4 : ℝ) ≤ 7/8))
    (by positivity) (by norm_num)).trans h.width)

theorem square_width (h : Regime H M l m) (hk : 3/2 < κ)
    (ht : H ^ (κ - 13/16) ≤ t) : H / m ≤ (t : ℝ)^2 := by
  have hH : 0 < H := by linarith [h.one]
  calc
    H / m ≤ H := div_le_self hH.le (by exact_mod_cast h.pos)
    _ = H ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ H ^ (κ - 13/16 + (κ - 13/16)) :=
      Real.rpow_le_rpow_of_exponent_le h.one (by linarith)
    _ = (H ^ (κ - 13/16))^2 := by rw [Real.rpow_add hH,sq]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ht 2

variable [Fact p.Prime] [Fact q.Prime] [Fact t.Prime]

theorem assemble (hr : 0 < r) (hu : r ≤ 1) (hm : Adequate r M)
    (h : Regime H M l m) (P : PrimeData H m p q t)
    (hh : hard = true → H/m ≤ (t : ℝ)^2) (a : Triple)
    (hp : RowModels p M) (hq : RowModels q M) (ht : RowModels t M)
    (hs : hard = true → SurfaceModels t d) :
    ∃ R : Rectangle (W r) H m a, Nonempty (BoxModel R p q t hard M (r^3) d) := by
  have hH : 0 < H := by linarith [h.one]
  have hm' : (0 : ℝ) < m := by exact_mod_cast h.pos
  have hL : 1 ≤ H / m := le_trans
    (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 5) P.first.1) (period_width h P.first)
  have hV := hL.trans (length_le h.one m)
  let R := rectangle hr hu hH h.pos a
  have hc : Control R.Y R.g (H^3 / m) (M/4) := by
    have h₁ := vertical_control hr hu hV (centre (H^3) m a.2.2 2)
    have hb : budget (8/r) ≤ M/4 := by linarith [hm.vertical]
    exact ⟨h₁.support,h₁.size.trans (mul_le_mul_of_nonneg_right hb (by positivity)),
      h₁.first.trans hb,h₁.second.trans hb⟩
  have hex := SquareAssembly.Spectrum.line
    (N := (p*q*t)^2) (Q := (p*q*t : ℕ)) R.Y R.g hH hm' (Nat.cast_pow _ _) hc
  have he : 4 * (M/4) = M := by ring
  rw [he] at hex
  obtain ⟨line,hmain,hmass⟩ := hex
  have h₁ := box_controlled hr hu hL (centre H m a.1 1)
  have h₂ := box_controlled hr hu hL (centre H m a.2.1 0)
  have hc' : 0 ≤ budget (cost (cost (8/r))) := by unfold budget cost; positivity
  refine ⟨R,⟨⟨support_pair hr hu hL hm.size,
    period_weights h₁ h₂ hc' hm.period (period_width h P.first) P.pm _ _,
    period_weights h₁ h₂ hc' hm.period (period_width h P.second) P.qm _ _,
    period_weights h₁ h₂ hc' hm.period (period_width h P.third) P.rm _ _,
    fun ht' => square_weights h₁ h₂ hc' hm.square (period_width h P.third)
      (hh ht') P.rm _ _,hp,hq,ht,hs,line,hmass,?_⟩⟩⟩
  rw [hmain]
  exact rectangle_riemann hr hu h.one h.pos hL hm.main p q t a

end BeyondBox.CubicWeights
