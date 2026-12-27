module

public import BeyondBox.CrossModuli.Packets
public import BeyondBox.CrossBoxes.Main

/-!
# Supply of transition triples
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.CrossModuli

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open BeyondBox.TwistCensus.Branch BeyondBox.TwistEuler

open BeyondBox.TwistCensus BeyondBox.CrossBase

variable {A B : ℤ} (hd : 4*A^3 + 27*B^2 ≠ 0)

open scoped Topology

def Supply (A B : ℤ) (P : ℕ) (c : ℝ) (s : Scale) : Prop :=
  ∃ S : Finset Triple, c*s.J*s.R*Real.log s.R^(factorCount A B - 1) ≤ (S.card:ℝ) ∧
    ∀ z ∈ S, Good A B P s z

variable {L : ℕ}

theorem many_boxes (hL : Large A B L) (F : Family (rootsAt hd) L)
    (s : Scale) (ht : 1 < s.t) (hj : F.M ≤ s.J)
    (I : Finset (Sides A B)) (ha : Apart I)
    (hu : ∀ u ∈ I, Aligned s u ∧ ∀ i, F.M ≤ u i)
    {d : ℝ} (hi : d * Real.log s.R ^ (factorCount A B-1) ≤ (I.card:ℝ)) :
    Supply A B (primorial L) (d * (∏ i, F.c i)/2) s := by
  refine ⟨I.biUnion (packet L s),?_,?_⟩
  · have hj' : 0 < s.J := (show 0 < s.t^2 from pow_pos (zero_lt_one.trans ht) _).trans_le s.j
    have hr : 0 < s.R := (show 0 < s.t^500 from pow_pos (zero_lt_one.trans ht) _).trans_le s.r
    have hc : 0 < ∏ i, F.c i := prod_pos fun i _ => F.pos i
    rw [card_biUnion (packets_disjoint hd hL s ha),Nat.cast_sum]
    refine le_trans ?_ (sum_le_sum (fun u h => packet_bound hd hL F (hu u h).1 hj (hu u h).2))
    rw [sum_const,nsmul_eq_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (by positivity))
    exact le_of_eq (by ring)
  · intro z hz
    obtain ⟨u,h₁,h₂⟩ := mem_biUnion.mp hz
    obtain ⟨x,hx,r,hr,rfl⟩ := packet_mem.mp h₂
    exact good_triple hd ht hL (hu u h₁).1 hx hr

theorem uniform_supply (hL : Large A B L) (F : Family (rootsAt hd) L) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∀ s : Scale, s.t = t →
      Supply A B (primorial L) c s := by
  obtain ⟨d,hd',hbox⟩ := CrossBoxes.boxes (factors_pos A B) (degree_cap hd)
  obtain ⟨R₀,hR⟩ := eventually_atTop.mp (hbox F.M)
  have hc : 0 < ∏ i, F.c i := prod_pos fun i _ => F.pos i
  refine ⟨d * (∏ i, F.c i)/2,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop F.M,eventually_ge_atTop R₀]
    with t ht hM h₀
  intro s he
  subst t
  have hj := hM.trans ((le_self_pow₀ ht.le (by decide : 2 ≠ 0)).trans s.j)
  have hr := h₀.trans ((le_self_pow₀ ht.le (by decide : 500 ≠ 0)).trans s.r)
  obtain ⟨I,hi,hu,ha⟩ := hR s.R hr
  refine many_boxes hd hL F s ht hj I ha ?_ hi
  intro u h
  obtain ⟨he,hp,hb⟩ := hu u h
  exact ⟨⟨he,fun i => (hp i).1,hb⟩,fun i => (hp i).2⟩

theorem supply (M : MeanData hd) :
    ∀ᶠ L : ℕ in atTop, ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∀ s : Scale, s.t = t →
      ∃ S : Finset Triple, c*s.J*s.R*Real.log s.R^(factorCount A B - 1) ≤ (S.card:ℝ) ∧
        ∀ z ∈ S, Good A B (primorial L) s z := by
  filter_upwards [large_eventual A B,eventual_tail 16] with L hL ht
  obtain ⟨F⟩ := family ht M (rootsAt_bound hd hL)
  exact uniform_supply hd hL F

end BeyondBox.CrossModuli
