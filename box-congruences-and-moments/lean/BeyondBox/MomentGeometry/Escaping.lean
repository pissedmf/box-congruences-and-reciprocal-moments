module

public import BeyondBox.MomentGeometry.Samples
public import BeyondBox.MomentGeometry.Rates
public import Mathlib.Topology.Sequences
public import BeyondBox.MomentGeometry.Dimension

/-!
# Extraction of counterexamples with a strict exponent margin
-/

@[expose] public section

noncomputable section

section

open Finset Filter
open scoped Classical

namespace BeyondBox.MomentGeometry.Arithmetic

open scoped Topology
open MomentGeometry.Contact

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}
  {d : Fin t → ℕ} {C₀ ε : ℝ}

theorem price_continuous (d : Fin t → ℕ) : Continuous (fun x => price x d) := by
  unfold price surcharge
  exact continuous_finsetSum _ (fun j _ => continuous_const.max
    ((continuous_const.mul continuous_id').sub continuous_const))

namespace Sample

variable (S : Sample ι d C₀)

def power := Real.logb S.p S.N

theorem high : 1 < (S.p : ℝ) := Sparse.prime_one S.p

theorem recover : (S.p : ℝ) ^ S.power = S.N :=
  Real.rpow_logb (zero_lt_one.trans S.high) S.high.ne' (Nat.cast_pos.mpr S.pos)

theorem lower (hd : 0 < univ.sup d) (h : ¬ Small d S.N S.p) :
    1 / ((univ.sup d : ℕ) : ℝ) < S.power := by
  unfold Small at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hd),← Real.rpow_lt_rpow_left_iff S.high,
    Real.rpow_one,Real.rpow_mul_natCast (Nat.cast_nonneg _),S.recover]
  exact_mod_cast hj.trans_le (pow_le_pow_right₀ S.pos (le_sup (mem_univ j)))

theorem upper : S.power ≤ 1 := by
  rw [← Real.rpow_le_rpow_left_iff S.high,Real.rpow_one,S.recover]
  exact Nat.cast_le.mpr S.size

theorem factor : cost d S.N S.p = (S.p : ℝ) ^ price S.power d := by
  have hp := zero_lt_one.trans S.high
  rw [price,Real.rpow_sum_of_pos hp]
  refine prod_congr rfl fun j _ => ?_
  have hm : Monotone (fun x : ℝ => (S.p : ℝ) ^ x) :=
    fun _ _ e => Real.rpow_le_rpow_of_exponent_le S.high.le e
  rw [surcharge,hm.map_max,Real.rpow_zero,Real.rpow_sub hp,Real.rpow_one,
    mul_comm,Real.rpow_mul_natCast hp.le,S.recover]

theorem loss (ε : ℝ) :
    (S.N : ℝ) ^ ε * cost d S.N S.p = (S.p : ℝ) ^ (S.power * ε + price S.power d) := by
  have hp := zero_lt_one.trans S.high
  rw [S.factor,Real.rpow_add hp,Real.rpow_mul hp.le,S.recover]

end Sample

/-- The bad sequence already has a common cardinality exponent, with
room between this exponent and the price paid at the limiting size. -/
structure Excess (ι : Type) [Fintype ι] [DecidableEq ι] (d : Fin t → ℕ) (C₀ : ℝ) where
  S : ℕ → Sample ι d C₀
  grows : Tendsto (fun i => (S i).p) atTop atTop
  regular : ∀ a, ∀ᶠ i in atTop, (S i).accepted a
  α : ℝ
  pos : 0 < α
  upper : α ≤ 1
  limit : Tendsto (fun i => (S i).power) atTop (𝓝 α)
  β : ℝ
  margin : price α d < β
  many : ∀ᶠ i in atTop, ((S i).p : ℝ) ^ β ≤ (S i).E.card

theorem escape (hd : 0 < univ.sup d) (he : 0 < ε)
    (bad : ¬ Estimate ι d C₀ ε (fun N p => ¬Small d N p)) :
    Nonempty (Excess ι d C₀) := by
  unfold Estimate at bad
  push Not at bad
  have fail (a : ℕ) : ∃ S : Sample ι d C₀, a < S.p ∧ ¬Small d S.N S.p ∧
      S.accepted a ∧ (S.p : ℝ) ^ (S.power * ε + price S.power d) < S.E.card := by
    let D := ((a+1:ℕ):ℝ)^Fintype.card ι
    have hD : 1 ≤ D := one_le_pow₀ (Nat.one_le_cast.mpr (Nat.succ_pos _))
    obtain ⟨S,hn,ha,h⟩ := bad a D hD
    rw [mul_assoc,S.loss] at h
    refine ⟨S,?_,hn,ha,lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) hD) h⟩
    by_contra! hpa
    have hlow : 1 ≤ (S.p : ℝ) ^ (S.power * ε + price S.power d) := by
      rw [← S.loss]
      exact one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow (Nat.one_le_cast.mpr S.pos) he.le) (cost_one _ _ _)
    have hu : (S.E.card : ℝ) ≤ D := by
      unfold D
      exact_mod_cast S.trivial.trans (Nat.pow_le_pow_left (by omega : S.p ≤ a+1) _)
    exact h.not_ge (hu.trans (le_mul_of_one_le_right (zero_le_one.trans hD) hlow))
  choose X hp hn hr hh using fail
  have hl (i) : (X i).power ∈ Set.Icc (1 / ((univ.sup d : ℕ) : ℝ)) 1 :=
    ⟨((X i).lower hd (hn i)).le,(X i).upper⟩
  obtain ⟨α,hα,u,hu,ht⟩ := isCompact_Icc.tendsto_subseq hl
  have h₀ : 0 < α := lt_of_lt_of_le (by positivity) hα.1
  obtain ⟨β,hb,hβ⟩ := exists_between (lt_add_of_pos_left (price α d) (mul_pos h₀ he))
  refine ⟨X ∘ u,?_,?_,α,h₀,hα.2,ht,β,hb,?_⟩
  · exact tendsto_atTop_mono (fun i => (hp (u i)).le) hu.tendsto_atTop
  · intro a
    filter_upwards [hu.tendsto_atTop.eventually (eventually_ge_atTop a)] with i hi
    exact fun x hx => (hr (u i) x hx).mono hi
  have hc := (ht.mul_const ε).add (((price_continuous d).tendsto α).comp ht)
  filter_upwards [hc.eventually (Ioi_mem_nhds hβ)] with i hi
  exact (Real.rpow_le_rpow_of_exponent_le (X (u i)).high.le hi.le).trans (hh (u i)).le

end BeyondBox.MomentGeometry.Arithmetic

end

/-!
## Choices of weights and margins before choosing a chart
-/

section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.MomentGeometry.Arithmetic

open scoped Topology
open MomentGeometry.Contact

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}
  {d : Fin t → ℕ} {C₀ : ℝ} {α β : ℝ}

theorem rational_rates (ha : 0 < α) (hu : α ≤ 1) (h : price α d < β) :
    ∃ θ r v : ℚ, Rates θ r v ∧ 0 < (v : ℝ) ∧ (v : ℝ) ≤ 1 ∧
    (α < (v : ℝ) ∨ (v : ℝ) = 1) ∧ price (θ:ℝ) d < β := by
  have ho : {x | price x d < β} ∈ 𝓝 α :=
    ((price_continuous d).tendsto α).eventually (Iio_mem_nhds h)
  obtain ⟨a,b,hmem,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ho
  obtain ⟨θ,hθ,hθ'⟩ := exists_rat_btwn (show α < b from hmem.2)
  have hp := ha.trans hθ
  have ht : price (θ : ℝ) d < β := hsub ⟨hmem.1.trans hθ,hθ'⟩
  have hv : ∃ v : ℚ, 0 < (v : ℝ) ∧ (v:ℝ) ≤ 1 ∧ (v:ℝ) < θ ∧
      (α < (v:ℝ) ∨ (v:ℝ) = 1) := by
    rcases hu.eq_or_lt with e|e
    · exact ⟨1,by norm_num,by norm_num,by simpa [e] using hθ,Or.inr (by norm_num)⟩
    obtain ⟨v,hv,hv'⟩ := exists_rat_btwn (lt_min e hθ)
    obtain ⟨hl,hh⟩ := lt_min_iff.mp hv'
    exact ⟨v,ha.trans hv,hl.le,hh,Or.inl hv⟩
  obtain ⟨v,hv,hv',hvt,hav⟩ := hv
  have hu' : max (2/3) (1/(θ:ℝ)) < 1/(v:ℝ) := by
    exact max_lt ((lt_div_iff₀ hv).mpr (by linarith)) (one_div_lt_one_div_of_lt hv hvt)
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hu'
  obtain ⟨hr₀,hr₁⟩ := max_lt_iff.mp hr
  exact ⟨θ,r,v,⟨hp,hr₀.le,(div_lt_iff₀ hp).mp hr₁,hv.le,(lt_div_iff₀ hv).mp hr'⟩,
    hv,hv',hav,ht⟩

/-- ζ is implicit as β - σ. All contact parameters are chosen before
taking any large members of the sequence. -/
structure Choice (ι : Type) [Fintype ι] (d : Fin t → ℕ) (α β : ℝ) where
  θ : ℚ
  r : ℚ
  v : ℚ
  rates : Rates θ r v
  pos : 0 < (v:ℝ)
  cap : (v:ℝ) ≤ 1
  above : α < (v:ℝ) ∨ (v:ℝ) = 1
  K : ℕ
  length : 3 < K
  σ : ℝ
  saving : loss ι d θ (Cluster.rate K) < σ
  slack : σ < β

theorem choose_rates (ι : Type) [Fintype ι] (ha : 0 < α) (hu : α ≤ 1)
    (h : price α d < β) : Nonempty (Choice ι d α β) := by
  obtain ⟨θ,r,v,hr,hv,hv',hav,hθ⟩ := rational_rates ha hu h
  obtain ⟨σ,hσ,hβ⟩ := exists_between hθ
  have hn := sub_pos.mpr hσ
  obtain ⟨K,hK⟩ := exists_nat_gt (max 3
    (Fintype.card ι * 3/(σ - price (θ:ℝ) d)))
  obtain ⟨hk,hk'⟩ := max_lt_iff.mp hK
  refine ⟨θ,r,v,hr,hv,hv',hav,K,by exact_mod_cast hk,σ,?_,hβ⟩
  rw [loss,Cluster.rate,← mul_div_assoc,add_comm,← lt_sub_iff_add_lt,
    div_lt_iff₀ (by linarith),mul_comm (σ - _)]
  exact (div_lt_iff₀ hn).mp hk'

theorem Excess.bound (X : Excess ι d C₀) (H : Choice ι d X.α X.β) :
    ∀ᶠ i in atTop, ((X.S i).N:ℝ) ≤ ((X.S i).p:ℝ) ^ (H.v:ℝ) := by
  have hv : ∀ᶠ i in atTop, (X.S i).power ≤ (H.v:ℝ) := by
    rcases H.above with h|h
    · exact X.limit.eventually (Iic_mem_nhds h)
    rw [h]
    exact Eventually.of_forall fun i => (X.S i).upper
  filter_upwards [hv] with i h
  exact (X.S i).recover.symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le (X.S i).high.le h)

end BeyondBox.MomentGeometry.Arithmetic

end
