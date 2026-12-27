module

public import BeyondBox.CurveValuation.Induce

/-!
# The distinguished Gauss valuation in direction zero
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

/-- The distinguished valuation gives X the small order rho/m. -/
def primary (T : Tape U) (I : Type) : Gauge T I where
  atIndex s := (T.v s.2).gauss (rho s / T.length s.2)
  height := 1
  tendsto := by
    refine (tendsto_const_nhds (x := (1:ℝ))).congr' (Eventually.of_forall fun s => ?_)
    change (1:ℝ) = ((T.v s.2).gauss (rho s/T.length s.2)).v X * T.length s.2 / rho s
    rw [Value.variable_value,div_mul_cancel₀ _ (T.pos s.2).ne',div_self (pos s).ne']

theorem primary_loss (T : Tape U) (I : Type) : (primary T I).loss = 0 := by
  change max (0:ℝ) (-1) = _
  exact max_eq_left (by norm_num)

theorem primary_good (I : Type) (hn : T.decode p ≠ 0) :
    ∃ r, (primary T I).Good p r := by
  obtain ⟨c,_,hc⟩ := T.degree p
  apply bounded (B := c) hn
  filter_upwards [project I hc,project I (T.small hn one_pos)] with s hd hs
  let D := T.v s.2
  let f := T.read s.2 p
  let r := rho s / T.length s.2
  have hr : 0 ≤ r := div_nonneg (pos s).le (T.pos _).le
  change |((D.gauss r).v f - (D.gauss 0).v f) / rho s| ≤ c
  obtain ⟨j,hj,he⟩ := D.selected r (show f ≠ 0 from hs.1)
  have hh := D.upper 0 j hj
  rw [mul_zero,add_zero] at hh
  have h₀ : (D.gauss 0).v f ≤ (D.gauss r).v f :=
    hh.trans (by rw [he]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hr))
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₀) (pos s).le),div_le_iff₀ (pos s)]
  obtain ⟨n,hn',hg⟩ := D.selected 0 (show f ≠ 0 from hs.1)
  rw [mul_zero,add_zero] at hg
  have hdeg : (n:ℝ) ≤ c*T.length s.2 := (show (n:ℝ) ≤ f.natDegree by
    exact_mod_cast le_natDegree_of_ne_zero hn').trans hd
  have hb : n*r ≤ c*rho s := by
    refine (mul_le_mul_of_nonneg_right hdeg hr).trans_eq ?_
    unfold r
    have := (T.pos s.2).ne'
    field_simp
  linarith [D.upper r n hn']

variable {K : Subfield U.Limit}

theorem primary_reads (I : Type) (h : K ≤ T.field) :
    ∃ D : Value K, (primary T I).Reads D := by
  apply induce
  intro x hx
  obtain ⟨p,q,hq,hp⟩ := h x.property
  have hn : T.decode p ≠ 0 := by rw [hp]; exact mul_ne_zero (by exact_mod_cast hx) hq
  obtain ⟨r,hr⟩ := primary_good I hn
  obtain ⟨t,ht⟩ := primary_good I hq
  exact ⟨p,q,r,t,hq,hp,hr,ht⟩

theorem primary_divisible {b : ι → ℕ} {f : ι → ℝ}
    (hf : Tendsto f U.l (𝓝 0))
    (hp : (primary T I).Good p r)
    (hd : ∀ᶠ i in U.l, X^(T.m i + b i) ∣ T.read i p ∧
      ∀ n, (T.v i).high ((T.read i p).coeff n) (f i)) :
    1 ≤ r := by
  have hg := (slower I hf).add (tendsto_const_nhds (x := (1:ℝ)))
  rw [zero_add] at hg
  apply le_of_tendsto_of_tendsto hg hp.2
  filter_upwards [hp.1,project I hd] with s hn h
  obtain ⟨n,hc,he⟩ := (T.v s.2).selected (rho s / T.length s.2) hn
  have hh : T.m s.2 + b s.2 ≤ n :=
    le_of_not_gt (fun hlt => hc ((X_pow_dvd_iff.mp h.1) _ hlt))
  have hm : T.length s.2 ≤ (n:ℝ) := by
    unfold Tape.length
    exact_mod_cast (Nat.le_add_right _ _).trans hh
  have h₁ : rho s ≤ n * (rho s / T.length s.2) := by
    have h := mul_le_mul_of_nonneg_right hm (div_nonneg (pos s).le (T.pos s.2).le)
    rwa [mul_div_cancel₀ _ (T.pos _).ne'] at h
  change f s.2 / rho s + 1 ≤
    ((T.v s.2).gauss (rho s / T.length s.2)).v (T.read s.2 p) / rho s
  rw [he,le_div_iff₀ (pos s),add_mul,one_mul,div_mul_cancel₀ _ (pos s).ne']
  exact add_le_add (h.2 n hc) h₁

end Gauge

end BeyondBox.CurveValuation
