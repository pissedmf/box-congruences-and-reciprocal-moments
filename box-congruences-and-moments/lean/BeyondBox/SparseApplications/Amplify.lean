module

public import BeyondBox.SparseApplications.Blocks

/-!
# Weighted exceptional tuples, including singular labels and small primes
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Curves
open scoped Classical

namespace BeyondBox.SparseApplications

namespace Weighted

open scoped Pointwise

variable {α β γ δ : Type*} [Fintype α] [Fintype β] {B K : ℝ}

theorem mass_of_imp {z : α → γ} (hm : BeyondBox.Grid.Mass z B) (hb : 0 ≤ B)
    (f : β → α) (hin : Function.Injective f) {u : β → δ}
    (h : ∀ x y, u x = u y → z (f x) = z (f y)) : BeyondBox.Grid.Mass u B := by
  intro t
  by_cases he : ∃ x, u x = t
  · obtain ⟨x,rfl⟩ := he
    refine le_trans (Nat.cast_le.mpr ?_) (hm (z (f x)))
    refine card_le_card_of_injOn f ?_ hin.injOn
    exact fun y hy => mem_filter.mpr ⟨mem_univ _,h y x (mem_filter.mp hy).2⟩
  have ht : (univ.filter fun x => u x = t) = ∅ := by
    ext x
    simp [show u x ≠ t from fun hx => he ⟨x,hx⟩]
  simpa only [ht,card_empty,Nat.cast_zero] using hb

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : Finset (ι → ℕ)}
  {p n k r d : ℕ} [Fact p.Prime] {F : Equations ι p} {P : ι → Poly p}
  {z : α → ι → ZMod p} {c : ι → ZMod p}

omit [Fintype α] [Fintype β] [DecidableEq ι] in
theorem TupleBound.restrict (ht : TupleBound Γ k (n+1) z B)
    (f : β → α) (hin : Function.Injective f) :
    TupleBound Γ k (n+1) (z ∘ f) B := by
  intro Q hQ T hT
  let g (v : Fin (n+1) → β) := f ∘ v
  have hg : Function.Injective g :=
    fun _ _ h => funext fun i => hin (congrFun h i)
  rw [← card_image_of_injective T hg]
  refine ht Q hQ _ ?_
  intro w hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  exact hT v hv

def expense (n k m r : ℕ) (K : ℝ) : ℝ :=
  Curves.root (n+1) (2*K^(n+2)) + 2 * threshold n k + (threshold n k : ℝ)^m + r

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S : Finset G} {l : G →+ ZMod p}

theorem large {u : α → Closure p} {v : α → ZMod p} {Q₀ : Poly p}
    (hp : threshold n k < p) (he : Q₀.natDegree = n+1)
    (hT : Slices Q₀ k (n+1) u v (B^(n+1)))
    (hu : BeyondBox.Grid.Mass u B) (hb : 0 ≤ B) (hK : 0 ≤ K)
    (hs : S.Nonempty) (hd : ((S+S).card : ℝ) ≤ K * S.card)
    (hv : ∀ a, v a ∈ S.image l) :
    (Fintype.card α : ℝ) ≤ Curves.root (n+1) (2*K^(n+2)) * B *
      Curves.root (n+1) (S.image l).card + 2 * (threshold n k * B) := by
  have hc (a) (ha : 0 < a) (ha' : a ≤ threshold n k) : (a : Closure p) ≠ 0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff _ p]
    exact Nat.not_dvd_of_pos_of_lt ha (ha'.trans_lt hp)
  obtain ⟨Q,hq,hb',hj⟩ := (all_degrees.{0} n k).choose_spec (Closure p) hc Q₀ he
  have ht := moments (v := v) (S := (n+1) • S.image l) hb hu (pow_nonneg hb _) (sum_observed hv) hT hq hj
  exact absorb (x := (Fintype.card α : ℝ)) (n := n)
    (Nat.cast_nonneg _) hb (pow_nonneg hK (n+2)) (Nat.cast_nonneg (S.image l).card)
    (mul_nonneg (Nat.cast_nonneg (threshold n k)) hb) (ht.trans (add_le_add
      (mul_le_mul_of_nonneg_right (measured_growth hs hd l (n+1)) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hb') hb) (by positivity))))

omit [DecidableEq ι] in
theorem mass_small (hm : BeyondBox.Grid.Mass z B) (hb : 0 ≤ B) :
    (Fintype.card α : ℝ) ≤ (p : ℝ)^Fintype.card ι * B := by
  let _ : DecidableEq (ι → ZMod p) := Classical.typeDecidableEq _
  have ht := count_by_targets univ z univ (fun _ _ => mem_univ _) hb (fun y _ => hm y)
  rwa [card_univ,card_univ,Fintype.card_fun,ZMod.card,Nat.cast_pow] at ht

set_option maxHeartbeats 650000 in
omit [DecidableEq ι] in
theorem retained {u : α → Closure p} (h : Parametrized F k z u P)
    (he : (polynomial c P).natDegree = n+1)
    (hT : Slices (polynomial c P) k (n+1) u (form c ∘ z) (B^(n+1)))
    (hm : BeyondBox.Grid.Mass z B) (hb : 0 ≤ B) (hK : 0 ≤ K)
    (hs : S.Nonempty) (hd : ((S+S).card : ℝ) ≤ K * S.card)
    (hv : ∀ a, form c (z a) ∈ S.image l) :
    (Fintype.card α : ℝ) ≤ expense n k (Fintype.card ι) 0 K *
      (B * Curves.root (n+1) (S.image l).card) := by
  let R := Curves.root (n+1) (S.image l).card
  let T := Curves.root (n+1) (2*K^(n+2))
  have hR : 1 ≤ R := Real.one_le_rpow
    (Nat.one_le_cast.mpr (hs.image l).card_pos) (by positivity)
  have hT' : 0 ≤ T := by unfold T Curves.root; positivity
  have hh : B ≤ B * R := le_mul_of_one_le_right hb hR
  have hr : 0 ≤ B * R := hb.trans hh
  simp only [expense,Nat.cast_zero,add_zero]
  by_cases hp : threshold n k < p
  · have hu : BeyondBox.Grid.Mass u B := mass_of_imp hm hb id Function.injective_id
      (fun x y e => funext fun i => (algebraMap (ZMod p) (Closure p)).injective
        (by simp only [id_eq,h.image,e]))
    have ha := large (l := l) hp he hT hu hb hK hs hd hv
    refine ha.trans ?_
    change T * B * R + 2 * (threshold n k * B) ≤
      (T + 2 * threshold n k + (threshold n k : ℝ) ^ Fintype.card ι) * (B * R)
    rw [add_mul,add_mul,mul_assoc T B R,← mul_assoc 2]
    exact (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hh (by positivity))).trans
        (le_add_of_nonneg_right (by positivity))
  have ht := mass_small hm hb
  refine ht.trans (mul_le_mul ?_ hh hb ?_)
  · exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (le_of_not_gt hp))
      _).trans (le_add_of_nonneg_left (add_nonneg hT' (by positivity)))
  exact add_nonneg (add_nonneg hT' (by positivity)) (by positivity)

end Weighted

end BeyondBox.SparseApplications
