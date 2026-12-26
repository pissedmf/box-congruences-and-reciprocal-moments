module

public import BeyondBox.Endpoint.Obstruction

/-!
# The criterion for every rational approximant via Legendre's theorem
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

theorem mild (hK : 0 < K) :
    ∀ᶠ r : ℚ in high, K*g r.den^3 < r.den := by
  let C := Tail.cost (1/6)
  have ht := tendsto_sqrt_atTop.comp large
  filter_upwards [ht.eventually (eventually_gt_atTop (K*C^3))] with r hr
  have hp : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have he : g r.den ≤ C * exp (1/6*log r.den) :=
    (gle _).trans (Tail.pointwise r.den_pos (by norm_num) (by norm_num))
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gnn _) he 3) hK.le
  refine hh.trans_lt ?_
  rw [mul_pow,← exp_natCast_mul,Nat.cast_ofNat,show 3*(1/6*log r.den) =
    log (√(r.den:ℝ)) by rw [log_sqrt hp.le]; ring,exp_log (by positivity),← mul_assoc]
  exact (mul_lt_mul_of_pos_right hr (by positivity : 0 < √(r.den:ℝ))).trans_eq
    (mul_self_sqrt hp.le)

theorem legendre (hK : 0 < K) (α : ℝ) :
    ∀ᶠ r : ℚ in high, severity α r ≤ K*g r.den^3 → ∃ n, r = α.convergent n := by
  filter_upwards [mild (show 0 < 2*K by positivity)] with r hr
  intro he
  apply Real.exists_rat_eq_convergent
  have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  rw [lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ hp.le
  unfold severity at he
  linarith only [he,hr]

theorem omit_initial (α : ℝ) (m : ℕ) :
    ∀ᶠ r : ℚ in high, ∀ n, r = α.convergent n → m ≤ n := by
  have he := (eventually_all_finset (range m)).mpr fun n _ =>
    den.eventually (eventually_gt_atTop (α.convergent n).den)
  filter_upwards [he] with r hr
  rintro n he
  by_contra! h
  have hi : (α.convergent n).den < r.den := hr n (mem_range.mpr h)
  exact hi.ne (congrArg Rat.den he.symm)

theorem regular (hi : Irrational α) (h : Tendsto (index α) atTop (𝓝 0)) :
    Regular α := by
  intro K hK
  obtain ⟨m,hm⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds
    (show 0 < 1/(2*K) by positivity)))
  filter_upwards [legendre hK α,omit_initial α m] with r he hu
  by_contra! hn
  obtain ⟨n,rfl⟩ := he hn
  exact hn.not_gt (to_large (CF.adjacent hi n) hK (hm n (hu n rfl)))

end Endpoint

end BeyondBox.Pairs
