module

public import BeyondBox.Frontiers.Orbits
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Recovering the leading constant and the exponent after deleting orbits
-/

@[expose] public section

noncomputable section

open Finset Filter Real Asymptotics
open scoped Classical

namespace BeyondBox.Frontiers

open scoped Topology

variable {ι G : Type*} [Group G] {l : Filter ι}
variable {T Y : ι → Type*} [∀ i, Fintype (T i)] [∀ i, MulAction G (T i)]
variable {proj : ∀ i, T i → Y i}

private theorem ratio_limit {u v E : ι → ℝ} (hp : ∀ᶠ i in l, 0 < v i)
    (h : ∀ i, 0 ≤ v i - u i ∧ v i - u i ≤ E i)
    (he : E =o[l] v) : Tendsto (fun i => u i/v i) l (𝓝 1) := by
  have hh : Tendsto (fun i => (v i-u i)/v i) l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ he.tendsto_div_nhds_zero
    · exact hp.mono fun i hi => div_nonneg (h i).1 hi.le
    exact hp.mono fun i hi => div_le_div_of_nonneg_right (h i).2 hi.le
  have ht := hh.const_sub 1
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hp] with i hi
  rw [sub_div,div_self hi.ne',sub_sub_cancel]

set_option maxHeartbeats 500000 in
/-- Small non-free locus and few collisions recover the full main term. The
parameter spaces, group actions and output types can vary with the index. -/
theorem free_asymptotic [Fintype G] (h : ∀ i, Preserves G (proj i))
    (hn : ∀ᶠ i in l, Nonempty (T i))
    (hb : (fun i => (B G (T i):ℝ)) =o[l] (fun i => (J G (T i):ℝ)))
    (hc : (fun i => (C (h i):ℝ)) =o[l] (fun i => (J G (T i):ℝ))) :
    Tendsto (fun i => (imageSize (proj i):ℝ) / ((Fintype.card (T i):ℝ)/Fintype.card G))
      l (𝓝 1) := by
  have hp : ∀ᶠ i in l, 0 < (J G (T i):ℝ) := by
    filter_upwards [hn] with i hi
    let _ := hi
    exact_mod_cast J_pos G (T i)
  have hf := ratio_limit (u:=fun i => (Fintype.card (T i):ℝ)/Fintype.card G)
    hp (fun i => free_quotient_bounds G (T i)) hb
  have hg := ratio_limit (u:=fun i => (imageSize (proj i):ℝ)) hp
    (fun i => ⟨(orbit_loss (h i)).1,(orbit_loss (h i)).2.trans
      (half_le_self (Nat.cast_nonneg _))⟩) hc
  have hh := hg.div hf (by norm_num)
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [hp,hn] with i hi hT
  let _ := hT
  have ht : 0 < (Fintype.card (T i):ℝ) := by exact_mod_cast Fintype.card_pos
  have hg' : 0 < (Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Pi.div_apply]
  field_simp

theorem leading_coefficient [Fintype G] (h : ∀ i, Preserves G (proj i))
    (hn : ∀ᶠ i in l, Nonempty (T i))
    (hb : (fun i => (B G (T i):ℝ)) =o[l] (fun i => (J G (T i):ℝ)))
    (hc : (fun i => (C (h i):ℝ)) =o[l] (fun i => (J G (T i):ℝ)))
    {R : ι → ℝ} {a : ℝ} (ht : Tendsto (fun i => (Fintype.card (T i):ℝ)/R i) l (𝓝 a)) :
    Tendsto (fun i => (imageSize (proj i):ℝ)/R i) l (𝓝 (a/Fintype.card G)) := by
  have hh := (free_asymptotic h hn hb hc).mul (ht.div_const (Fintype.card G:ℝ))
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [hn] with i hi
  let _ := hi
  have hj : 0 < (Fintype.card (T i):ℝ) := by exact_mod_cast Fintype.card_pos
  have hg : 0 < (Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  by_cases hz : R i = 0
  · simp [hz]
  field_simp

private theorem kept_power {j k c d ε : ℝ}
    (hj : 1 ≤ j) (hd : 0 ≤ d) (he : 0 ≤ ε)
    (hk : j^(1-ε) ≤ k) (hk' : k ≤ j) (hc : c ≤ j^(1+ε))
    (h : k^2 ≤ d*(k+c)) : j^(1-3*ε) ≤ 2*d := by
  have hp := zero_lt_one.trans_le hj
  have hl : j ≤ j^(1+ε) :=
    (rpow_one j).symm.le.trans (rpow_le_rpow_of_exponent_le hj (by linarith))
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hp (1+ε))
  calc
    _ = (j^(1-ε))^2 := by
      rw [← rpow_add hp,sq,← rpow_add hp]
      ring_nf
    _ ≤ k^2 := pow_le_pow_left₀ (by positivity) hk _
    _ ≤ d*(k+c) := h
    _ ≤ d*(j^(1+ε)+j^(1+ε)) := mul_le_mul_of_nonneg_left (add_le_add (hk'.trans hl) hc) hd
    _ = _ := by ring

set_option maxHeartbeats 500000 in
/-- Arbitrary orbit deletions are allowed. Only the retained orbit count
and ordered collisions among those retained enter the hypotheses. -/
theorem retained_exponent (h : ∀ i, Preserves G (proj i))
    (S : ∀ i, Finset (Orbits G (T i)))
    (hj : Tendsto (fun i => (J G (T i):ℝ)) l atTop)
    (hk : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, (J G (T i):ℝ)^(1-ε) ≤ (S i).card)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      ((collisions (S i) (induced (h i))).card:ℝ) ≤ (J G (T i):ℝ)^(1+ε)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, (J G (T i):ℝ)^(1-ε) ≤ imageSize (proj i) := by
  intro ε he
  have he' : 0 < ε/4 := by positivity
  have hr := ((tendsto_rpow_atTop he').comp hj).eventually (eventually_ge_atTop 2)
  filter_upwards [hj.eventually (eventually_ge_atTop 1),hr,hk _ he',hc _ he']
    with i hi hu h₁ h₂
  let j := (J G (T i):ℝ)
  change 1 ≤ j at hi
  change 2 ≤ j^(ε/4) at hu
  have hp := zero_lt_one.trans_le hi
  have hK : ((S i).card:ℝ) ≤ j := Nat.cast_le.mpr (card_le_univ _)
  have hb := kept_power hi (Nat.cast_nonneg (α:=ℝ) (imageSize (proj i))) he'.le h₁ hK h₂
    (by exact_mod_cast retained_second (h i) (S i))
  have ht := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ j^(1-ε))
  rw [← rpow_add hp,show 1-ε+ε/4=1-3*(ε/4) by ring] at ht
  change j^(1-ε) ≤ _
  linarith

theorem full_exponent (h : ∀ i, Preserves G (proj i))
    (hj : Tendsto (fun i => (J G (T i):ℝ)) l atTop)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, (C (h i):ℝ) ≤ (J G (T i):ℝ)^(1+ε)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, (J G (T i):ℝ)^(1-ε) ≤ imageSize (proj i) := by
  refine retained_exponent h (fun _ => univ) hj ?_ hc
  intro ε he
  filter_upwards [hj.eventually (eventually_ge_atTop 1)] with i hi
  rw [card_univ]
  exact (rpow_le_rpow_of_exponent_le hi (by linarith : 1-ε ≤ 1)).trans_eq (rpow_one _)

end BeyondBox.Frontiers
