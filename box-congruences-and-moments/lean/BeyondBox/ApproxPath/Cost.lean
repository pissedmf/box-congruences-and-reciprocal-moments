module

public import BeyondBox.ApproxPath.Mesh

/-!
# Relative exceptional counts from a centered variance
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.MultiplierMoment
open scoped Classical

namespace BeyondBox.ApproxPath

/-- Scale conditions for a test on the entire Cartesian product of length ranges. -/
structure Prepared (q : ℕ) (H L v R : ℝ) : Prop where
  hq : 0 < q
  hL : 1 ≤ L
  hH : L ≤ H
  hbig : q*L ≤ H*H
  hv : 0 < v
  hv' : v ≤ 1
  hR : 0 < R
  hsmall : 16*R ≤ v*L

/-- The first and second moments at these scales. -/
structure Moments (q X : ℕ) (R : ℝ) : Prop where
  bias : ∀ x y z : ℕ, x ≤ X → y ≤ X → z ≤ X →
    |mean q (initial x) (initial y) (initial z) - D q x y z| ≤
      R * ((x:ℝ)*y + ((x:ℝ)+y+1)*z)/q
  variance : ∀ x y z : ℕ, x ≤ X → y ≤ X → z ≤ X →
    (∑ a ∈ units q, ((F q a (initial x) (initial y) (initial z):ℝ) -
      mean q (initial x) (initial y) (initial z)) ^ 2) ≤
      (q.totient:ℝ) * R * (D q x y z + (z:ℝ)^2)

def leastD (q : ℕ) (H L : ℝ) := H*H*L/q

def pointBad (q : ℕ) (v : ℝ) (x y z : ℕ) :=
  (units q).filter (fun a : ℕ => v/2*D q x y z < |error q a x y z|)

variable {q X x y z : ℕ} {H L v R : ℝ}

namespace Prepared

theorem pos (h : Prepared q H L v R) : 0 < leastD q H L := by
  have hp := zero_lt_one.trans_le h.hL
  have ht := hp.trans_le h.hH
  have hq := h.hq
  unfold leastD
  positivity

theorem main (h : Prepared q H L v R) (hx : H ≤ x) (hy : H ≤ y) (hz : L ≤ z) :
    leastD q H L ≤ D q x y z := by
  have hp := zero_lt_one.trans_le h.hL
  have ht := hp.trans_le h.hH
  unfold leastD D
  gcongr

theorem second (h : Prepared q H L v R) (hx : H ≤ x) (hy : H ≤ y) (hz : L ≤ z) :
    leastD q H L * (D q x y z + (z:ℝ)^2) ≤ 2*(D q x y z)^2 := by
  have hp := zero_lt_one.trans_le h.hL
  have ht := hp.trans_le h.hH
  have hm := h.main hx hy hz
  have hq : (0:ℝ) < q := by exact_mod_cast h.hq
  have h₁ := mul_le_mul_of_nonneg_right hm (h.pos.trans_le hm).le
  have h₂ : leastD q H L * (z:ℝ)^2 ≤ (D q x y z)^2 := by
    rw [leastD,D,div_pow,div_mul_eq_mul_div,div_le_div_iff₀ hq (by positivity)]
    calc
      _ = (H*H)*(q*L)*(z:ℝ)^2*q := by ring
      _ ≤ ((x:ℝ)*y)*((x:ℝ)*y)*(z:ℝ)^2*q := by
        have hxy : H*H ≤ (x:ℝ)*y := by gcongr
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul hxy (h.hbig.trans hxy) (by positivity)
            (by positivity)) (by positivity)) (by positivity)
      _ = _ := by ring
  linarith

theorem bias (h : Prepared q H L v R) (hm : Moments q X R)
    (hx : x ∈ band X H) (hy : y ∈ band X H) (hz : z ∈ band X L) :
    |mean q (initial x) (initial y) (initial z) - D q x y z| ≤ v/4*D q x y z := by
  obtain ⟨_,hx',h₁⟩ := band_mem.mp hx
  obtain ⟨_,hy',h₂⟩ := band_mem.mp hy
  obtain ⟨_,hz',h₃⟩ := band_mem.mp hz
  have ha := h.hH.trans h₁
  have hb := h.hH.trans h₂
  refine (hm.bias _ _ _ hx' hy' hz').trans ?_
  rw [D,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hr {w : ℝ} (hw : L ≤ w) : R ≤ v/16*w := by
    have hh := h.hsmall.trans (mul_le_mul_of_nonneg_left hw h.hv.le)
    linarith
  have hc : L ≤ (x:ℝ)*y := ha.trans (le_mul_of_one_le_right (by positivity) (h.hL.trans hb))
  have r₁ := mul_le_mul_of_nonneg_right (hr h₃) (show 0 ≤ (x:ℝ)*y by positivity)
  have r₂ := mul_le_mul_of_nonneg_right (hr ha) (show 0 ≤ (y:ℝ)*z by positivity)
  have r₃ := mul_le_mul_of_nonneg_right (hr hb) (show 0 ≤ (x:ℝ)*z by positivity)
  have r₄ := mul_le_mul_of_nonneg_right (hr hc) (Nat.cast_nonneg (α:=ℝ) z)
  linarith only [r₁,r₂,r₃,r₄]

theorem markov (h : Prepared q H L v R) (hm : Moments q X R)
    (hx : x ∈ band X H) (hy : y ∈ band X H) (hz : z ∈ band X L) :
    ((pointBad q v x y z).card:ℝ)*(v^2*leastD q H L) ≤ 32*q*R := by
  obtain ⟨_,hx',h₁⟩ := band_mem.mp hx
  obtain ⟨_,hy',h₂⟩ := band_mem.mp hy
  obtain ⟨_,hz',h₃⟩ := band_mem.mp hz
  have hb := h.bias hm hx hy hz
  have hD := h.pos.trans_le (h.main h₁ h₂ h₃)
  let c (a : ℕ) := ((F q a (initial x) (initial y) (initial z):ℝ) -
      mean q (initial x) (initial y) (initial z))
  have hi (a : ℕ) (ha : a ∈ pointBad q v x y z) : (v/4*D q x y z)^2 ≤ c a ^ 2 := by
    have he := (mem_filter.mp ha).2
    have ha' : |error q a x y z| ≤ |c a| +
        |mean q (initial x) (initial y) (initial z) - D q x y z| := by
      unfold error c
      exact abs_sub_le _ _ _
    rw [← sq_abs (c a)]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith [h.hv]) hD.le) (by linarith) _
  have hR := h.hR
  have hh := h.pos
  have hs : ((pointBad q v x y z).card:ℝ)*(v/4*D q x y z)^2 ≤
      (q:ℝ)*R*(D q x y z+(z:ℝ)^2) := by
    calc
      _ = ∑ _ ∈ pointBad q v x y z, (v/4*D q x y z)^2 := by simp
      _ ≤ ∑ a ∈ pointBad q v x y z, c a ^ 2 := sum_le_sum hi
      _ ≤ ∑ a ∈ units q, c a ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := (hm.variance _ _ _ hx' hy' hz').trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) hR.le) (by positivity))
  apply le_of_mul_le_mul_right _ (show 0 < (D q x y z)^2 by positivity)
  have hl := mul_le_mul_of_nonneg_right hs hh.le
  have ht := mul_le_mul_of_nonneg_left (h.second h₁ h₂ h₃) (show 0 ≤ (q:ℝ)*R by positivity)
  linarith only [hl,ht]

end Prepared

/-- These finite lists test all initial boxes, without grids in their definition. -/
def listed (q X : ℕ) (H L v : ℝ) := (units q).filter fun a : ℕ =>
  ∃ x ∈ band X H, ∃ y ∈ band X H, ∃ z ∈ band X L, v*D q x y z < |error q a x y z|

def gridBoxes (X : ℕ) (H L v : ℝ) :=
  mesh X H v ×ˢ (mesh X H v ×ˢ mesh X L v)

theorem listed_subset (hv : 0 < v) (hv' : v ≤ 1) :
    listed q X H L v ⊆
      (gridBoxes X H L v).biUnion (fun p => pointBad q v p.1 p.2.1 p.2.2) := by
  intro a ha
  obtain ⟨hu,x,hx,y,hy,z,hz,hfail⟩ := mem_filter.mp ha
  by_contra he
  apply hfail.not_ge
  refine interpolate hv hv' ?_ hx hy hz
  intro i hi j hj k hk
  by_contra! hf
  exact he (mem_biUnion.mpr ⟨(i,j,k),mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,hk⟩⟩,
    mem_filter.mpr ⟨hu,hf⟩⟩)

theorem listed_cost (h : Prepared q H L v R) (hm : Moments q X R) :
    ((listed q X H L v).card:ℝ)*(v^2*leastD q H L) ≤
      (gridBoxes X H L v).card * (32*q*R) := by
  let G := gridBoxes X H L v
  let f (p : ℕ × ℕ × ℕ) := pointBad q v p.1 p.2.1 p.2.2
  have hb : (listed q X H L v).card ≤ ∑ p ∈ G, (f p).card :=
    (card_le_card (listed_subset h.hv h.hv')).trans card_biUnion_le
  have hc := h.pos
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity)).trans ?_
  rw [Nat.cast_sum,Finset.sum_mul,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hx,hp'⟩ := mem_product.mp hp
  obtain ⟨hy,hz⟩ := mem_product.mp hp'
  exact h.markov hm (mesh_subset _ _ _ hx) (mesh_subset _ _ _ hy) (mesh_subset _ _ _ hz)

end BeyondBox.ApproxPath
