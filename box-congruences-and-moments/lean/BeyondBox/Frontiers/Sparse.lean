module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# A vanishing prediction per lattice above the square-root transition
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.Frontiers

open scoped Topology


variable {X ζ c C m : ℝ}

def height (X ζ : ℝ) := X^(1/2+ζ)

def rootScale (X ζ : ℝ) := (height X ζ)^2 / √X

def area (X ζ m : ℝ) := (height X ζ)^2/m^2

theorem root_ratio (hX : 0 < X) (ζ : ℝ) : rootScale X ζ / height X ζ = X^ζ := by
  rw [rootScale,height,rpow_add hX,← sqrt_eq_rpow]
  field_simp

private theorem inverse_square (hX : 0 < X) (ζ K : ℝ) :
    ((K*X^ζ)^2)⁻¹ = 1/K^2 * X^(-(2*ζ)) := by
  rw [rpow_neg hX.le,mul_comm (2:ℝ) ζ,rpow_mul hX.le,rpow_two,mul_pow,mul_inv,one_div]

/-- Both constants in the comparability of the square part are retained. -/
theorem sparse_bounds (hX : 0 < X) (hc : 0 < c)
    (hl : c*rootScale X ζ ≤ m) (hu : m ≤ C*rootScale X ζ) :
    c*X^ζ ≤ m/height X ζ ∧ m/height X ζ ≤ C*X^ζ ∧
      1/C^2 * X^(-(2*ζ)) ≤ area X ζ m ∧ area X ζ m ≤ 1/c^2 * X^(-(2*ζ)) := by
  have hh : 0 < height X ζ := by unfold height; positivity
  have ha := div_le_div_of_nonneg_right hl hh.le
  have hb := div_le_div_of_nonneg_right hu hh.le
  rw [mul_div_assoc,root_ratio hX] at ha
  rw [mul_div_assoc,root_ratio hX] at hb
  have hp : 0 < c*X^ζ := by positivity
  have hm := hp.trans_le ha
  have hC := hm.trans_le hb
  refine ⟨ha,hb,?_⟩
  have hsq : area X ζ m = ((m / height X ζ)^2)⁻¹ := by rw [area,div_pow,inv_div]
  rw [hsq,← inverse_square hX,← inverse_square hX]
  exact ⟨(inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀ hm.le hb 2),
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀ hp.le ha 2)⟩

variable {ι : Type*} {l : Filter ι} {x u : ι → ℝ}

theorem sparse_limits (hζ : 0 < ζ) (hx : Tendsto x l atTop) (hc : 0 < c)
    (h : ∀ᶠ i in l, c*rootScale (x i) ζ ≤ u i ∧ u i ≤ C*rootScale (x i) ζ) :
    Tendsto (fun i => u i / height (x i) ζ) l atTop ∧
    Tendsto (fun i => area (x i) ζ (u i)) l (𝓝 0) := by
  have xp := hx.eventually (eventually_gt_atTop 0)
  constructor
  · refine tendsto_atTop.2 fun b => ?_
    have ht := (tendsto_rpow_atTop hζ).comp hx
    filter_upwards [xp,h,ht.eventually (eventually_ge_atTop (b/c))] with i hp hi hb
    exact ((div_le_iff₀ hc).mp hb).trans ((mul_comm _ _).le.trans
      (sparse_bounds hp hc hi.1 hi.2).1)
  have ht := ((tendsto_rpow_neg_atTop (by positivity : 0 < 2*ζ)).comp hx).const_mul (1/c^2)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => by unfold area; positivity) ?_ ht
  filter_upwards [xp,h] with i hp hi
  exact (sparse_bounds hp hc hi.1 hi.2).2.2.2

/-- Even an empty lattice cell has relative discrepancy one. -/
theorem integer_discrepancy (n : ℕ) {p : ℝ} (hp : 0 < p) (hu : p ≤ 1/2) :
    1 ≤ |(n:ℝ)/p-1| := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hh : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hd : 2 ≤ (n:ℝ)/p := (le_div_iff₀ hp).mpr (by linarith)
  exact le_abs.mpr (.inl (by linarith))

theorem no_relative_limit [l.NeBot] (n : ι → ℕ) (hp : ∀ᶠ i in l, 0 < u i)
    (hu : Tendsto u l (𝓝 0)) : ¬Tendsto (fun i => (n i:ℝ)/u i) l (𝓝 1) := by
  intro h
  obtain ⟨i,hi,h₁,h₂⟩ := (hp.and ((hu.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
    (Metric.tendsto_nhds.mp h 1 zero_lt_one))).exists
  rw [Real.dist_eq] at h₂
  exact h₂.not_ge (integer_discrepancy (n i) hi h₁)

theorem sparse_obstruction [l.NeBot] (n : ι → ℕ) (hζ : 0 < ζ)
    (hx : Tendsto x l atTop) (hc : 0 < c)
    (h : ∀ᶠ i in l, c*rootScale (x i) ζ ≤ u i ∧ u i ≤ C*rootScale (x i) ζ) :
    ¬Tendsto (fun i => (n i:ℝ)/area (x i) ζ (u i)) l (𝓝 1) := by
  refine no_relative_limit n ?_ (sparse_limits hζ hx hc h).2
  filter_upwards [hx.eventually (eventually_gt_atTop 0),h] with i hp hi
  have hu : 0 < u i := lt_of_lt_of_le (by unfold rootScale height; positivity) hi.1
  unfold area height
  positivity

end BeyondBox.Frontiers
