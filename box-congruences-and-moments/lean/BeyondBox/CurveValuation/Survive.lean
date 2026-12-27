module

public import BeyondBox.CurveValuation.Primary
public import BeyondBox.CurveValuation.Samples

/-!
# Survival of initial terms in the distinguished valuation
-/

@[expose] public section

noncomputable section

open Filter Polynomial BeyondBox.Size BoxMoments BoxMoments.Scaling
open scoped Classical Topology

namespace BeyondBox.CurveValuation

open Stage

variable {ι I : Type} {U : Stream ι} {T : Tape U}

namespace Gauge

variable {P : Gauge T I} {p q : T.Code} {r t : ℝ}

theorem Good.ne (h : P.Good p r) : T.decode p ≠ 0 := by
  intro hz
  obtain ⟨_,hn,hs,he⟩ := (h.1.and ((P.null hz (r+1)).and (h.2.eventually
    (gt_mem_nhds (lt_add_one r))))).exists
  exact (hs hn).not_ge (le_of_lt he)

variable {K : Subfield U.Limit} {D : Value K}

theorem survives (hD : (primary T I).Reads D)
    (W : ∀ s : Stage ι I, Value (U.F s.2))
    (hw : ∀ s : Stage ι I, ∀ p : T.Code,
      (W s).v (U.read s.2 (T.token p)) = ((primary T I).atIndex s).v (T.read s.2 p))
    {y : U.Ring} (hy : y ∈ T.samples) (x : K) (he : U.take y = x)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in l U I, ∃ a, |a| ≤ ε * rho s ∧
      (W s).scale.Exact (U.read s.2 y) a) : D.scale.Exact x 0 := by
  obtain ⟨p,q,hq,hp⟩ := hy
  obtain ⟨r,hr⟩ := primary_good I hq
  have hx := h 1 one_pos
  have hq' : ∀ᶠ s in l U I, U.read s.2 (T.token q) ≠ 0 := by
    apply project I (U := U) (P := fun i => U.read i (T.token q) ≠ 0)
    have hn : T.token q ∉ U.null := fun hm => hq (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
    filter_upwards [U.unit (T.token q) hn 1 one_pos] with i hi
    exact fun hz => hi (by rw [hz]; exact (U.D i).zero _)
  have ht : Tendsto (fun s : Stage ι I => (W s).v (U.read s.2 y) / rho s) (l U I) (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro t ht
      filter_upwards [h (-(t/2)) (by linarith)] with s hs
      obtain ⟨a,ha,hv⟩ := hs
      rw [equal_values ((W s).exact hv.nz) hv,lt_div_iff₀ (pos s)]
      linarith [(abs_le.mp ha).1,mul_neg_of_neg_of_pos ht (pos s)]
    intro t ht
    filter_upwards [h (t/2) (half_pos ht)] with s hs
    obtain ⟨a,ha,hv⟩ := hs
    rw [equal_values ((W s).exact hv.nz) hv,div_lt_iff₀ (pos s)]
    linarith [(abs_le.mp ha).2,mul_pos ht (pos s)]
  have hg : (primary T I).Good p r := by
    refine ⟨?_,?_⟩
    · filter_upwards [hx,hq'] with s hs hq'
      obtain ⟨_,_,hs⟩ := hs
      have hn : U.read s.2 (T.token p) ≠ 0 := by
        rw [hp,map_mul]
        exact mul_ne_zero hs.nz hq'
      intro hz
      change aeval (T.z s.2) (T.read s.2 p) ≠ 0 at hn
      exact hn (by rw [hz,map_zero])
    have hm := ht.add hr.2
    rw [zero_add] at hm
    refine hm.congr' ?_
    filter_upwards [hx,hq'] with s hs hq'
    obtain ⟨_,_,hs⟩ := hs
    simp only [rate,← hw,hp,map_mul,(W s).mul hs.nz hq',add_div]
  have hr' : T.decode p = (x:U.Limit) * T.decode q := by
    change U.take (T.token p) = _
    rw [hp,map_mul,he]
    rfl
  have hn : x ≠ 0 := fun hz => hg.ne (by rw [hr',hz,Subfield.coe_zero,zero_mul])
  have he' := hD.value hn hq hr' hg hr
  rw [sub_self] at he'
  exact he' ▸ D.exact hn

end Gauge

end BeyondBox.CurveValuation
