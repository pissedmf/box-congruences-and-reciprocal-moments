module

public import BeyondBox.Endpoint.Adjacent

/-!
# The cubic error compared to consecutive denominators
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

namespace CF

variable {b : ℚ}

theorem severity_nn (α : ℝ) (r : ℚ) : 0 ≤ severity α r :=
  mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (abs_nonneg _)

theorem Link.compare (e : Link α r b) :
    severity α r * b.den ≤ (r.den:ℝ)^2 ∧
    (r.den:ℝ)^2 ≤ 2 * severity α r * b.den := by
  obtain ⟨θ,hθ,ht,he⟩ := e.mix
  have hr : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hb : 0 < (b.den:ℝ) := by exact_mod_cast b.den_pos
  have hp : 0 < (b.den:ℝ)+θ*r.den := by positivity
  have hd : (α-(r:ℝ)) * r.den * (b.den+θ*r.den) =
      (b.num:ℝ)*r.den - (r.num:ℝ)*b.den := by
    rw [Rat.cast_def,sub_mul,div_mul_cancel₀ _ hr.ne']
    linarith only [congrArg (fun x : ℝ => x*(r.den:ℝ)) he]
  have hh := (congrArg (fun x : ℝ => |x|) hd).trans e.det
  rw [abs_mul,abs_mul,abs_of_pos hr,abs_of_pos hp] at hh
  have hu : severity α r * (b.den+θ*r.den) = (r.den:ℝ)^2 := by
    unfold severity
    linarith only [congrArg (fun x : ℝ => x*(r.den:ℝ)^2) hh]
  rw [← hu,show 2*severity α r*b.den = severity α r*(2*b.den) by ring]
  have hi := severity_nn α r
  exact ⟨mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hi,
    mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_le (α:=ℝ) |>.mpr e.grow]) hi⟩

end CF

def ratio (r b : ℚ) := g r.den^3 * b.den / (r.den:ℝ)^2

def index (α : ℝ) (n : ℕ) := ratio (α.convergent n) (α.convergent (n+1))

theorem ratio_nn (r b : ℚ) : 0 ≤ ratio r b := by
  have := gnn r.den
  unfold ratio; positivity

theorem index_nn (α : ℝ) (n : ℕ) : 0 ≤ index α n := ratio_nn _ _

theorem index_factor (α : ℝ) (n : ℕ) :
    index α n * (α.convergent n).den^2 =
      g (α.convergent n).den^3 * (α.convergent (n+1)).den := by
  have := (α.convergent n).den_pos
  unfold index ratio
  exact div_mul_cancel₀ _ (by positivity)

end Endpoint

end BeyondBox.Pairs
