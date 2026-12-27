module

public import BeyondBox.SquareTail.Selection
public import Mathlib.Data.ZMod.Basic

/-!
# An interpolation tree inside one joint residue class
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareTail

variable {A F B : Finset Site} {j : Axis} {x : Site} {T a b c : ℝ} {p q l K : ℕ}

def same (B : Finset Site) (j : Axis) (p : ℕ) :=
  ∀ x ∈ B, ∀ y ∈ B, (p : ℤ) ∣ coord y j - coord x j

def colour (p q l : ℕ) (x : Site) : ZMod p × ZMod q × ZMod l :=
  (x.1,x.2.1,x.2.2)

theorem room (hf : F.Nonempty) (hp : p.Prime) (hq : q.Prime) (hl : l.Prime) :
    ∃ B : Finset Site, B ⊆ F ∧ B.Nonempty ∧
      (F.card:ℝ) ≤ (p:ℝ)*q*l*(B.card:ℝ) ∧ same B .d p ∧ same B .u q ∧ same B .v l := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero l := ⟨hl.ne_zero⟩
  let f := colour p q l
  obtain ⟨z,hz,he⟩ := densest F hf f
  let B := F.filter (fun x => f x = z)
  have hc : ((F.image f).card : ℝ) ≤ (p:ℝ)*q*(l:ℝ) := by
    have h := card_le_univ (F.image f)
    rw [Fintype.card_prod,Fintype.card_prod,ZMod.card,ZMod.card,ZMod.card,← mul_assoc] at h
    exact_mod_cast h
  have hh (x) (hx : x ∈ B) (y) (hy : y ∈ B) : f x = f y :=
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  refine ⟨B,filter_subset _ _,?_,he.trans (mul_le_mul_of_nonneg_right hc (by positivity)),?_,?_,?_⟩
  · obtain ⟨x,hx,hx'⟩ := mem_image.mp hz
    exact ⟨x,mem_filter.mpr ⟨hx,hx'⟩⟩
  · exact fun x hx y hy => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp
      (congrArg Prod.fst (hh x hx y hy))
  · exact fun x hx y hy => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp
      (congrArg (fun z => z.2.1) (hh x hx y hy))
  · exact fun x hx y hy => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ l).mp
      (congrArg (fun z => z.2.2) (hh x hx y hy))

theorem children_mono (h : B ⊆ A) : children B x j ⊆ children A x j := by
  cases j
  · exact roots_mono h
  · exact mids_mono h
  · exact tips_mono h

theorem child_bound (h : B ⊆ A) (hx : x ∈ B) (hs : same B j p) (hp : passes A T j p x) :
    ((children B x j).card : ℝ) ≤ T^25 := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hp.2
  intro z hz
  refine mem_filter.mpr ⟨children_mono h hz,?_⟩
  obtain ⟨y,hy,rfl⟩ := child_realized hz
  exact hs x hx y hy

theorem Selected.caps (h : Selected A F T a b c p q l) (hb : B ⊆ F) (hn : B.Nonempty)
    (hd : same B .d p) (hu : same B .u q) (hv : same B .v l) :
    Caps B (T^25) (T^25) (T^25) := by
  have hs := hb.trans h.subset
  constructor
  · obtain ⟨x,hx⟩ := hn
    exact child_bound hs hx hd (h.clear _ (hb hx)).1
  · intro d hd'
    obtain ⟨u,v,hx⟩ := mem_roots.mp hd'
    exact child_bound hs hx hu (h.clear _ (hb hx)).2.1
  · intro d _ u hu'
    obtain ⟨v,hx⟩ := mem_mids.mp hu'
    exact child_bound hs hx hv (h.clear _ (hb hx)).2.2

theorem Selected.auxiliary {s : ℕ} {y : Fin s → Site}
    (h : Selected A F T a b c p q l) (hb : B ⊆ F) (hy : ∀ i, y i ∈ B)
    (hK : (K : ℝ) ≤ T) (hd : same B .d p) (hu : same B .u q) (hv : same B .v l) :
    Auxiliary y K p q l := by
  refine ⟨h.first.prime,h.second.prime,h.third.prime,?_,?_,?_,h.pq.symm,h.pl.symm,h.ql.symm,
    fun i k => hd _ (hy k) _ (hy i),fun i k => hu _ (hy k) _ (hy i),
    fun i k => hv _ (hy k) _ (hy i),fun i => (h.clear _ (hb (hy i))).1.1,
    fun i => (h.clear _ (hb (hy i))).2.1.1,fun i => (h.clear _ (hb (hy i))).2.2.1⟩
  · exact_mod_cast hK.trans_lt h.first.large
  · exact_mod_cast hK.trans_lt h.second.large
  · exact_mod_cast hK.trans_lt h.third.large

theorem Selected.volume (h : Selected A F T a b c p q l) :
    a*b*c ≤ (p:ℝ)*q*l*T^60 ∧ (p:ℝ)*q*l*T^60 ≤ 4096*a*b*c := by
  rw [show (p:ℝ)*q*l*T^60 = (p*T^20)*(q*T^20)*(l*T^20) by ring]
  have ha : 0 ≤ a := by linarith [h.first.upper, show (0:ℝ) ≤ p*T^20 by positivity]
  have hb : 0 ≤ b := by linarith [h.second.upper,show (0:ℝ) ≤ q*T^20 by positivity]
  have hc : 0 ≤ c := by linarith [h.third.upper,show (0:ℝ) ≤ l*T^20 by positivity]
  constructor
  · gcongr
    · exact h.first.lower
    · exact h.second.lower
    · exact h.third.lower
  · rw [show 4096*a*b*c = (16*a)*(16*b)*(16*c) by ring]
    exact mul_le_mul (mul_le_mul h.first.upper h.second.upper (by positivity) (by positivity))
      h.third.upper (by positivity) (by positivity)

end BeyondBox.SquareTail
