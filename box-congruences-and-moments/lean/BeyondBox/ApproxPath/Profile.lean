module

public import BeyondBox.ApproxPath.Cost
public import BeyondBox.ApproxPath.Powers

/-!
# Power-scale counts and capping of exceptional lists
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.MultiplierMoment
open scoped Classical

namespace BeyondBox.ApproxPath

/-- A profile consists of exponents for the long and short lower cutoffs,
the tolerance and the list cap. -/
structure Profile where
  a : ℝ
  b : ℝ
  g : ℝ
  c : ℝ
  hb : 0 < b
  ha : b ≤ a
  hlong : 1+b ≤ a+a
  hg : 0 < g
  hshort : g < b
  room : 2-2*a-b+5*g < c

namespace Profile

variable (p : Profile)

def raw (q : ℕ) := listed q (q^3) ((q:ℝ)^p.a) ((q:ℝ)^p.b) ((q:ℝ)^(-p.g))

def cap (q : ℕ) :=
  if ((p.raw q).card:ℝ) ≤ (q:ℝ)^p.c then p.raw q else ∅

theorem cap_bound (q : ℕ) : ((p.cap q).card:ℝ) ≤ (q:ℝ)^p.c := by
  rw [cap]
  split
  · assumption
  rw [card_empty,Nat.cast_zero]
  positivity

theorem prep {ε : ℝ} (he : ε < p.b-p.g) :
    ∀ᶠ q : ℕ in atTop, Prepared q ((q:ℝ)^p.a) ((q:ℝ)^p.b) ((q:ℝ)^(-p.g)) ((q:ℝ)^ε) := by
  filter_upwards [grow (A:=16) he zero_lt_one,eventually_gt_atTop (0:ℕ)] with q h hq
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq'' : 0 < (q:ℝ) := by positivity
  refine ⟨hq,Real.one_le_rpow hq' p.hb.le,Real.rpow_le_rpow_of_exponent_le hq' p.ha,
    ?_,by positivity,Real.rpow_le_one_of_one_le_of_nonpos hq' (neg_nonpos.mpr p.hg.le),
    by positivity,?_⟩
  · have hh := Real.rpow_le_rpow_of_exponent_le hq' p.hlong
    rwa [Real.rpow_add hq'',Real.rpow_add hq'',Real.rpow_one] at hh
  rw [← Real.rpow_add hq'',show -p.g+p.b=p.b-p.g by ring]
  simpa only [one_mul] using h.le

theorem net_size {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ H : ℝ,
      ((mesh (q^3) H ((q:ℝ)^(-p.g))).card:ℝ) ≤ (q:ℝ)^(p.g+ε) := by
  filter_upwards [log_slow (half_pos he),
    grow (A:=602) (show ε/2 < ε by linarith) zero_lt_one,
    eventually_gt_atTop (0:ℕ)] with q hlog hbig hq
  intro H
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q:ℝ) := by positivity
  refine (mesh_card (by positivity) (by positivity) H).trans ?_
  rw [Nat.cast_pow,Real.log_pow,Real.rpow_neg hp.le,div_inv_eq_mul,Real.rpow_add hp]
  have hh := Real.one_le_rpow hq' (half_pos he).le
  have hg := Real.one_le_rpow hq' p.hg.le
  norm_num
  linarith only [mul_le_mul_of_nonneg_right hlog (show 0 ≤ (q:ℝ)^p.g by positivity),
    mul_le_mul_of_nonneg_right hbig.le (show 0 ≤ (q:ℝ)^p.g by positivity),
    one_le_mul_of_one_le_of_one_le hh hg]

theorem moment_scale (hb : BiasBound) (hv : VarBound) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, Moments q (q^3) ((q:ℝ)^ε) := by
  have ht : Tendsto (fun q : ℕ => q^3) atTop atTop :=
    tendsto_atTop_mono (fun q => Nat.le_self_pow (by decide : 3 ≠ 0) q) tendsto_id
  filter_upwards [ht.eventually (hb (ε/3) (by positivity)),
    ht.eventually (hv (ε/3) (by positivity)),eventually_gt_atTop (0:ℕ)] with q h₁ h₂ hq
  have heq : ((q^3:ℕ):ℝ)^(ε/3) = (q:ℝ)^ε := by
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity)]
    congr 1
    norm_num
    ring
  rw [← heq]
  have hle : q ≤ q^3 := Nat.le_self_pow (by decide) _
  exact ⟨fun x y z => h₁ q x y z hq hle,fun x y z => h₂ q x y z hq hle⟩

theorem raw_bound (hb : BiasBound) (hv : VarBound) {c : ℝ}
    (hc : 2-2*p.a-p.b+5*p.g < c) :
    ∀ᶠ q : ℕ in atTop, ((p.raw q).card:ℝ) ≤ (q:ℝ)^c := by
  obtain ⟨ε,hε,he,hc'⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < p.b-p.g ∧
      3*(p.g+ε)+1+ε < c + (2*(-p.g)+(p.a+p.a+p.b-1)) := by
    refine ⟨min ((p.b-p.g)/2) ((c-(2-2*p.a-p.b+5*p.g))/8),?_,?_,?_⟩
    · exact lt_min (by linarith [p.hshort]) (by linarith)
    · exact (min_le_left _ _).trans_lt (by linarith [p.hshort])
    · linarith [min_le_right ((p.b-p.g)/2) ((c-(2-2*p.a-p.b+5*p.g))/8)]
  filter_upwards [p.prep he,moment_scale hb hv hε,p.net_size hε,
    grow (A:=32) hc' zero_lt_one] with q hr hm hn hcq
  have hq : 0 < (q:ℝ) := by exact_mod_cast hr.hq
  have hv' := hr.hv
  have hp := hr.pos
  have hcost := listed_cost hr hm
  apply le_of_mul_le_mul_right _ (show 0 < ((q:ℝ)^(-p.g))^2*
      leastD q ((q:ℝ)^p.a) ((q:ℝ)^p.b) by positivity)
  refine hcost.trans ?_
  have hgrid : ((gridBoxes (q^3) ((q:ℝ)^p.a) ((q:ℝ)^p.b) ((q:ℝ)^(-p.g))).card:ℝ) ≤
      ((q:ℝ)^(p.g+ε))^3 := by
    rw [gridBoxes,card_product,card_product,Nat.cast_mul,Nat.cast_mul,
      show ((q:ℝ)^(p.g+ε))^3 = (q:ℝ)^(p.g+ε) * ((q:ℝ)^(p.g+ε) * (q:ℝ)^(p.g+ε)) by ring]
    exact mul_le_mul (hn _) (mul_le_mul (hn _) (hn _) (by positivity) (by positivity))
      (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right hgrid (by positivity)).trans ?_
  have hleft : ((q:ℝ)^(p.g+ε))^3 * (32*q*(q:ℝ)^ε) =
      32*(q:ℝ)^(3*(p.g+ε)+1+ε) := by
    rw [Real.rpow_add hq (3*(p.g+ε)+1) ε,Real.rpow_add hq (3*(p.g+ε)) 1,
      mul_comm (3:ℝ) (p.g+ε),Real.rpow_mul hq.le,
      Real.rpow_one,Real.rpow_ofNat]
    ring
  have hright : (q:ℝ)^c * (((q:ℝ)^(-p.g))^2 *
      leastD q ((q:ℝ)^p.a) ((q:ℝ)^p.b)) =
      (q:ℝ)^(c+(2*(-p.g)+(p.a+p.a+p.b-1))) := by
    rw [leastD,Real.rpow_add hq c,Real.rpow_add hq (2*(-p.g)),
      mul_comm (2:ℝ) (-p.g),Real.rpow_mul hq.le,Real.rpow_two,Real.rpow_sub_one hq.ne',
      Real.rpow_add hq (p.a+p.a),Real.rpow_add hq p.a]
  rw [hleft,hright]
  simpa only [one_mul] using hcq.le

theorem cap_eventually (hb : BiasBound) (hv : VarBound) :
    ∀ᶠ q : ℕ in atTop, p.cap q = p.raw q := by
  filter_upwards [p.raw_bound hb hv p.room] with q hh
  exact ite_eq_left hh

theorem pass {q a x y z : ℕ} (ha : a ∈ units q) (h : a ∉ p.raw q)
    (hx : x ∈ band (q^3) ((q:ℝ)^p.a)) (hy : y ∈ band (q^3) ((q:ℝ)^p.a))
    (hz : z ∈ band (q^3) ((q:ℝ)^p.b)) :
    |error q a x y z| ≤ (q:ℝ)^(-p.g)*D q x y z :=
  le_of_not_gt fun hf => h (mem_filter.mpr ⟨ha,x,hx,y,hy,z,hz,hf⟩)

end Profile

end BeyondBox.ApproxPath
