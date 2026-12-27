module

public import BeyondBox.SphereBands.Cover

/-!
# The full lattice band and its cap specialization
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereBands

variable {d : ℕ} {R H a r : ℝ} {x : Fin d → ℤ} {v : Fin d → ℝ}

def band (R H a : ℝ) (v : Fin d → ℝ) :=
  (cube d R).filter fun x => OnSphere R x ∧ |(∑ i, v i * (x i : ℝ)) - a| ≤ H

theorem mem_band (hR : 0 ≤ R) :
    x ∈ band R H a v ↔ OnSphere R x ∧ |(∑ i, v i * (x i : ℝ)) - a| ≤ H := by
  rw [band, mem_filter]
  exact ⟨And.right, fun h =>
    ⟨Fintype.mem_piFinset.mpr fun i => mem_integers (coord_bound h.1 hR i), h⟩⟩

theorem OneBand.uniform (h : OneBand d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R H a : ℝ) (v : Fin d → ℝ),
      2 ≤ R → 0 ≤ H → (∑ i, v i^2) = 1 →
      ((band R H a v).card : ℝ) ≤ C * (1+H) * R ^ ((d : ℝ)-3+ε) := by
  obtain ⟨C, hC, hc⟩ := h ε hε
  exact ⟨C, hC, fun R H a v hR hH hv =>
    hc R H a v _ hR hH hv (fun _ hx => (mem_band (by linarith : 0 ≤ R)).mp hx)⟩

/-- A cap of chordal radius r centred at Rv, on the sphere of radius R. -/
def cap (R r : ℝ) (v : Fin d → ℝ) :=
  (cube d R).filter fun x => OnSphere R x ∧ (∑ i, ((x i : ℝ) - R*v i)^2) ≤ r^2

theorem chord_sq (hx : OnSphere R x) (hv : (∑ i, v i^2) = 1) :
    (∑ i, ((x i : ℝ) - R*v i)^2) =
      2*R*(R - ∑ i, v i * (x i : ℝ)) := by
  calc
    _ = ∑ i, ((x i : ℝ)^2 - 2*R*(v i*(x i : ℝ)) + R^2 * v i^2) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hv]
      unfold OnSphere at hx
      rw [hx]
      ring

theorem cap_eq_band (hR : 0 < R) (hv : (∑ i, v i^2) = 1) :
    cap R r v = band R (r^2 / (2*R)) R v := by
  ext x
  rw [cap, band, mem_filter, mem_filter]
  refine and_congr_right fun _ => and_congr_right fun hx => ?_
  have h0 : 0 ≤ (∑ i, ((x i : ℝ) - R*v i)^2) := sum_nonneg fun _ _ => sq_nonneg _
  rw [chord_sq hx hv] at h0 ⊢
  have hp : 0 < 2*R := by positivity
  have h := nonneg_of_mul_nonneg_right h0 hp
  rw [abs_sub_comm, abs_of_nonneg h, le_div_iff₀ hp, mul_comm (2*R)]

theorem OneBand.cap_bound (h : OneBand 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R r : ℝ) (v : Fin 3 → ℝ),
      2 ≤ R → 0 ≤ r → (∑ i, v i^2) = 1 →
      ((cap R r v).card : ℝ) ≤ C * (1+r^2/(2*R)) * R^ε := by
  obtain ⟨C, hC, hc⟩ := h.uniform ε hε
  refine ⟨C, hC, ?_⟩
  intro R r v hR _ hv
  have hp : 0 < R := by linarith
  rw [cap_eq_band hp hv]
  simpa using hc R (r^2/(2*R)) R v hR (by positivity) hv

end BeyondBox.SphereBands
