module

public import BeyondBox.Avoid.Type
public import BeyondBox.Endpoint.Index
public import Mathlib.Algebra.Squarefree.Basic

/-!
# The squarefree part of the actual continued fraction denominators
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

open Grids
namespace Cantor

variable {b M P r : ℕ} {U V X Y Z Δ : ℝ}

open Endpoint

def core (b : ℕ) := Classical.choose (Classical.choose_spec (exists_sq_mul_squarefree b))

theorem core_spec (b : ℕ) : Squarefree (core b) ∧ ∃ s, b = core b*s^2 := by
  have h := Classical.choose_spec (Classical.choose_spec (exists_sq_mul_squarefree b))
  refine ⟨h.2,Classical.choose (exists_sq_mul_squarefree b),?_⟩
  exact h.1.symm.trans (mul_comm _ _)

theorem accuracy (h : Irrational α) (n : ℕ) :
    |α-(α.convergent n:ℝ)| ≤ 1/((α.convergent n).den:ℝ)^2 := by
  let r := α.convergent n
  have he := CF.adjacent h n
  have ht := (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr he.grow)
    (CF.severity_nn _ _)).trans he.compare.1
  have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  change (r.den:ℝ)^3*|α-(r:ℝ)| * r.den ≤ (r.den:ℝ)^2 at ht
  change |α-(r:ℝ)| ≤ 1/(r.den:ℝ)^2
  field_simp at ht ⊢
  linarith

def full_core (α : ℝ) :=
  Tendsto (fun n => log (core (α.convergent n).den)/log (α.convergent n).den)
    atTop (𝓝 1)

theorem Regular.convergents (h : Regular α) : full_core α := by
  have ht := Endpoint.den.comp (CF.tends h.irrational)
  rw [full_core,Metric.tendsto_nhds]
  intro ε he
  filter_upwards [ht.eventually h.squarefree,ht.eventually
    (tendsto_natCast_atTop_atTop.eventually (log_square (show 0 < ε/4 by positivity))),
    ht.eventually (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ)))]
    with n hn hs hl
  let r := α.convergent n
  let q := r.den
  change 1 < (q:ℝ) at hl
  have hp := zero_lt_one.trans hl
  have hx := log_pos hl
  obtain ⟨s,hd⟩ := (core_spec q).2
  have hd' : 0 < core q := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ hd.symm) r.den_pos
  have hc : 0 < (core q:ℝ) := by exact_mod_cast hd'
  have hu : (core q:ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd r.den_pos (dvd_of_mul_right_eq _ hd.symm)
  have ha : |α-(r.num:ℝ)/q| ≤ 1/(q:ℝ)^2 := by
    have := accuracy h.irrational n
    rwa [Rat.cast_def] at this
  have hv : (q:ℝ) ≤ core q*(log q)^4 := hn _ ha _ _ hd
  change (log q)^2 ≤ (q:ℝ)^(ε/4) at hs
  have h₀ : (q:ℝ) ≤ core q * (q:ℝ)^(ε/2) := by
    refine hv.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    rw [show ε/2=ε/4+ε/4 by ring,rpow_add hp,show log q^4=(log q)^2*(log q)^2 by ring]
    gcongr
  have hh := log_le_log hp h₀
  rw [log_mul hc.ne' (by positivity),log_rpow hp] at hh
  change dist (log (core q)/log q) 1 < ε
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hx,div_lt_iff₀ hx]
  constructor <;> nlinarith [log_le_log hc hu]

end Cantor

end Correlation

end BeyondBox.Pairs
