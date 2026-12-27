module

public import BeyondBox.CommonFrequency.Maximal
public import BeyondBox.CommonFrequency.Rows

/-!
# Representing two simultaneous cutoffs by additive characters
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q Q z l u M m U : ℕ} [NeZero q]

omit [NeZero q] in
theorem hits_interval (hl : l ≤ u) (hu : u < q) {x : ℕ} (hx : x < q) :
    hits (x : ZMod q) (u-l) l = if l < x ∧ x ≤ u then 1 else 0 := by
  have he (i : ℕ) (hi : i ∈ segmentN (u-l)) :
      ((l : ZMod q) + i = x) ↔ (i = x-l ∧ l < x) := by
    obtain ⟨h₀,h₁⟩ := mem_Icc.mp hi
    have h : l+i < q := by omega
    rw [← Nat.cast_add,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt hx]
    omega
  unfold hits
  rw [sum_congr rfl fun i hi => if_congr (he i hi) rfl rfl]
  by_cases h : l < x
  · simp only [h,and_true,true_and,sum_ite_eq',segmentN,mem_Icc]
    split_ifs <;> first | rfl | omega
  · simp [h]

def idx (q : ℕ) (p : ℕ × ℕ) : ZMod q := p.1
def loc (q : ℕ) (p : ℕ × ℕ) : ZMod q := p.2

theorem sites_subset (z : ℕ) (hu : u ≤ U) (hm : m ≤ M) (Q l : ℕ) :
    sites Q z l u m ⊆ sites Q z 0 U M := by
  intro p hp
  obtain ⟨hj,hw⟩ := mem_product.mp hp
  obtain ⟨hw,hc⟩ := mem_filter.mp hw
  exact mem_product.mpr ⟨Icc_subset_Icc le_rfl hm hj,mem_filter.mpr
    ⟨Ioc_subset_Ioc (Nat.zero_le _) hu hw,hc⟩⟩

theorem sites_bound (Q z U M : ℕ) :
    sites Q z 0 U M ⊆ segmentN M ×ˢ segmentN U := by
  intro p hp
  obtain ⟨hj,hw⟩ := mem_product.mp hp
  exact mem_product.mpr ⟨hj,mem_Icc.mpr (mem_Ioc.mp (mem_filter.mp hw).1)⟩

theorem sites_energy {T : ℕ} [NeZero T] (p : ℕ × ℕ → ZMod T) (b : ℕ × ℕ → ℂ)
    (t : ZMod T) (hl : l ≤ u) (hu : u ≤ U) (hm : m ≤ M) (hU : U < q) (hM : M < q)
    (Q z : ℕ) :
    energy (sites Q z l u m) p b t ≤ maximal (sites Q z 0 U M) p (idx q) (loc q) b t := by
  refine le_trans (le_of_eq ?_) (maximal_dominates _ _ _ _ _ t (0 : ZMod q) l
    (hm.trans hM.le) (show u-l ≤ q by omega))
  unfold energy
  have he : sites Q z l u m =
      (sites Q z 0 U M).filter (fun i => i.1 ≤ m ∧ l < i.2 ∧ i.2 ≤ u) := by
    ext i
    simp only [sites,segmentN,mem_product,mem_filter,mem_Icc,mem_Ioc]
    omega
  rw [he,sum_filter]
  congr 2
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hj,hv⟩ := mem_product.mp (sites_bound Q z U M hi)
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  obtain ⟨_,hv₂⟩ := mem_Icc.mp hv
  have hj' := hits_interval (Nat.zero_le m) (hm.trans_lt hM) (hj₂.trans_lt hM)
  simp only [Nat.sub_zero,Nat.cast_zero,show 0 < i.1 from hj₁,true_and] at hj'
  rw [restrict,restrict,loc,idx,hj',hits_interval hl (hu.trans_lt hU) (hv₂.trans_lt hU)]
  split_ifs <;> simp_all

def invPhase (Q z : ℕ) (k : ZMod Q) (p : ℕ × ℕ) : ZMod Q :=
  -k * point Q z p

def majorant (q Q z U M : ℕ) [NeZero q] [NeZero Q] (k t : ZMod Q) : ℝ :=
  maximal (sites Q z 0 U M) (invPhase Q z k) (idx q) (loc q) (fun _ => 1) t

theorem majorant_nn (q Q z U M : ℕ) [NeZero q] [NeZero Q] (k t : ZMod Q) :
    0 ≤ majorant q Q z U M k t := maximal_nn _ _ _ _ _ _

end BeyondBox.CommonFrequency
