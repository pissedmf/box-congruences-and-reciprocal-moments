module

public import BeyondBox.CurveValuation.Gauge

/-!
# Products, sums and changes of representative at the slow scale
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

theorem Good.mul (hp : P.Good p r) (hq : P.Good q t) : P.Good (p*q) (r+t) := by
  refine ⟨?_,(hp.2.add hq.2).congr' ?_⟩
  · filter_upwards [hp.1,hq.1] with s hs ht
    rw [map_mul]
    exact mul_ne_zero hs ht
  filter_upwards [hp.1,hq.1] with s hs ht
  simp only [rate,map_mul,(P.atIndex s).mul hs ht,add_div]

theorem Good.cancel (hm : P.Good (p*q) r) (hq : P.Good q t) :
    P.Good p (r-t) := by
  have he : ∀ᶠ s in l U I, T.read s.2 p ≠ 0 := by
    filter_upwards [hm.1] with s hs
    rw [map_mul] at hs
    exact (mul_ne_zero_iff.mp hs).1
  refine ⟨he,(hm.2.sub hq.2).congr' ?_⟩
  filter_upwards [he,hq.1] with s hs ht
  simp only [rate,map_mul,(P.atIndex s).mul hs ht,add_div,add_sub_cancel_right]

theorem Good.add {a : ℝ} (hp : P.Good p r) (hq : P.Good q t) (hs : P.Good (p+q) a) :
    min r t ≤ a := by
  apply le_of_tendsto_of_tendsto (hp.2.min hq.2) hs.2
  filter_upwards [hp.1,hq.1,hs.1] with s ha hb hc
  rw [map_add] at hc
  simp only [rate,map_add,min_div_div_right (pos s).le]
  exact div_le_div_of_nonneg_right ((P.atIndex s).add ha hb hc) (pos s).le

theorem Good.unique (hp : P.Good p r) (hq : P.Good q t)
    (he : T.decode p = T.decode q) : r = t :=
  tendsto_nhds_unique (P.keep he hp).2 hq.2

theorem Good.lower {a c : ℝ} {f : ι → ℝ} (hp : P.Good p r)
    (hf : Tendsto f U.l (𝓝 0))
    (hd : ∀ᶠ i in U.l, ((T.read i p).natDegree:ℝ) ≤ c * T.length i ∧
      ∀ n, (T.v i).high ((T.read i p).coeff n) (f i)) (ha : a = -c * P.loss) :
    a ≤ r := by
  have ht := (slower I hf).sub (P.falling.const_mul c)
  rw [zero_sub,← neg_mul,← ha] at ht
  apply le_of_tendsto_of_tendsto ht hp.2
  filter_upwards [hp.1,project I hd] with s hn he
  exact P.estimate s hn he.2 he.1

theorem compact_limit {S : Type} (u : Ultrafilter S) (f : S → ℝ) (B : ℝ)
    (h : ∀ᶠ s in u, |f s| ≤ B) : ∃ x, Tendsto f u (𝓝 x) := by
  have hh : Set.Icc (-B) B ∈ u.map f := by
    change ∀ᶠ s in u, f s ∈ Set.Icc (-B) B
    exact h.mono fun _ hi => abs_le.mp hi
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map f) hh
  exact ⟨x,hx⟩

theorem bounded {B : ℝ} (hn : T.decode p ≠ 0)
    (h : ∀ᶠ s in l U I, |((P.atIndex s).v (T.read s.2 p) - T.base s.2 p) / rho s| ≤ B) :
    ∃ r, P.Good p r := by
  obtain ⟨r,hr⟩ := compact_limit (ultra U I) _ _ h
  refine ⟨r,(project I (T.small hn one_pos)).mono fun _ hi => hi.1,?_⟩
  have ht := hr.add (slower I (T.tends hn))
  rw [add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun s => ?_)
  simp only [index,rate,sub_div,sub_add_cancel]

end Gauge

end BeyondBox.CurveValuation
