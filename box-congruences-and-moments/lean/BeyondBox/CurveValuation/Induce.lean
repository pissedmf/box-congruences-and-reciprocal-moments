module

public import BeyondBox.CurveValuation.Good

/-!
# A real valuation of every represented coefficient field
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

variable {K : Subfield U.Limit}

def Covered (P : Gauge T I) (K : Subfield U.Limit) :=
  ∀ x : K, x ≠ 0 → ∃ (p q : T.Code) (r t : ℝ), T.decode q ≠ 0 ∧
    T.decode p = (x:U.Limit) * T.decode q ∧ P.Good p r ∧ P.Good q t

def Reads (P : Gauge T I) (D : Value K) :=
  ∀ x : K, x ≠ 0 → ∀ {p q : T.Code} {b : ℝ}, T.decode q ≠ 0 →
    T.decode p = (x:U.Limit) * T.decode q → P.Good q b → P.Good p (D.v x + b)

theorem induce (h : P.Covered K) : ∃ D : Value K, P.Reads D := by
  have exists_rate (x : K) : ∃ a : ℝ, (x = 0 → a = 0) ∧
      (x ≠ 0 → ∀ {p q : T.Code} {b : ℝ}, T.decode q ≠ 0 →
        T.decode p = (x:U.Limit) * T.decode q → P.Good q b → P.Good p (a+b)) := by
    by_cases hx : x = 0
    · exact ⟨0,fun _ => rfl,fun h => (h hx).elim⟩
    obtain ⟨p,q,r,t,hq,hp,hr,ht⟩ := h x hx
    refine ⟨r-t,fun h => (hx h).elim,?_⟩
    intro _ p' q' b _ hp' hb
    have he : T.decode (p*q') = T.decode (p'*q) := by
      rw [map_mul,map_mul,hp,hp']
      ring
    rw [show r-t+b = r+b-t by ring]
    exact (P.keep he (hr.mul hb)).cancel ht
  choose v hv using exists_rate
  have hm {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : v (x*y) = v x + v y := by
    obtain ⟨p,q,r,t,hq,hp,_,ht⟩ := h x hx
    obtain ⟨u,w,a,b,hw,hu,_,hb⟩ := h y hy
    have he : T.decode (p*u) = ((x*y:K):U.Limit) * T.decode (q*w) := by
      rw [map_mul,map_mul,hp,hu,Subfield.coe_mul]
      ring
    have hn : T.decode (q*w) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hw
    have h₁ := (hv (x*y)).2 (mul_ne_zero hx hy) hn he (ht.mul hb)
    have h₂ := ((hv x).2 hx hq hp ht).mul ((hv y).2 hy hw hu hb)
    linarith [h₁.unique h₂ rfl]
  have hs {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : x+y ≠ 0) :
      min (v x) (v y) ≤ v (x+y) := by
    obtain ⟨p,q,r,t,hq,hp,_,ht⟩ := h x hx
    obtain ⟨u,w,a,b,hw,hu,_,hb⟩ := h y hy
    have he : T.decode (p*w+u*q) = ((x+y:K):U.Limit) * T.decode (q*w) := by
      rw [map_add,map_mul,map_mul,map_mul,hp,hu,Subfield.coe_add]
      ring
    have hn : T.decode (q*w) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hw
    have h₁ := (hv (x+y)).2 hz hn he (ht.mul hb)
    have h₂ := (((hv x).2 hx hq hp ht).mul hb).add (((hv y).2 hy hw hu hb).mul ht) h₁
    rw [min_le_iff] at h₂ ⊢
    rcases h₂ with h₂|h₂
    · left; linarith
    right; linarith
  exact ⟨⟨v,(hv 0).1 rfl,hm,hs⟩,fun x => (hv x).2⟩

theorem Reads.value {D : Value K} (h : P.Reads D) {x : K} (hx : x ≠ 0)
    (hq : T.decode q ≠ 0) (hp : T.decode p = (x:U.Limit) * T.decode q)
    (hr : P.Good p r) (ht : P.Good q t) : D.v x = r-t := by
  linarith [hr.unique (h x hx hq hp ht) rfl]

theorem Reads.terms {D : Value K} (h : P.Reads D) {x : K} (hx : x ≠ 0)
    (hq : T.decode q ≠ 0) (hp : T.decode p = (x:U.Limit) * T.decode q)
    (hr : ∃ r, P.Good p r) (ht : ∃ t, P.Good q t) :
    Tendsto (fun s => ((P.atIndex s).v (T.read s.2 p) - T.base s.2 p -
      ((P.atIndex s).v (T.read s.2 q) - T.base s.2 q)) / rho s)
      (l U I) (𝓝 (D.v x)) := by
  obtain ⟨r,hr⟩ := hr
  obtain ⟨t,ht⟩ := ht
  have hn : T.decode p ≠ 0 := by rw [hp]; exact mul_ne_zero (by exact_mod_cast hx) hq
  have h' := (hr.2.sub (slower I (T.tends hn))).sub (ht.2.sub (slower I (T.tends hq)))
  rw [sub_zero,sub_zero,← h.value hx hq hp hr ht] at h'
  refine h'.congr' (Eventually.of_forall fun s => ?_)
  simp only [index,rate,sub_div]

end Gauge

end BeyondBox.CurveValuation
