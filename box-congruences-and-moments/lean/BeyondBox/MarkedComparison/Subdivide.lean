module

public import BeyondBox.MarkedComparison.Bands
public import BeyondBox.MarkedComparison.BV

/-!
# Disjoint dyadic subdivision of the designated band
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Real

def piece (A : Finset ℕ) (n : ℕ) :=
  A.filter (fun p => 2^n < p ∧ p ≤ 2 * 2^n)

def pieceIndices (A : Finset ℕ) (N : ℕ) :=
  (range N).filter fun n => (piece A n).Nonempty

theorem pieces_cover (A : Finset ℕ) {N : ℕ} (hA : ∀ q ∈ A, 1 < q ∧ q ≤ 2^N) :
    A = (pieceIndices A N).biUnion (piece A) := by
  ext q
  constructor
  · intro hq
    have hs := hA q hq
    have he (K : ℕ) (h : q ≤ 2^K) : ∃ i < K, q ∈ piece A i := by
      induction K with
      | zero => simp only [pow_zero] at h; omega
      | succ K ih =>
        by_cases he : q ≤ 2^K
        · obtain ⟨i,hi,hv⟩ := ih he
          exact ⟨i,by omega,hv⟩
        · rw [pow_succ'] at h
          exact ⟨K, Nat.lt_succ_self _, mem_filter.mpr ⟨hq,lt_of_not_ge he,h⟩⟩
    obtain ⟨i,hi,hv⟩ := he N hs.2
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,⟨q,hv⟩⟩,hv⟩
  · intro hq
    obtain ⟨i,_,hv⟩ := mem_biUnion.mp hq
    exact (mem_filter.mp hv).1

theorem pieces_disjoint (A : Finset ℕ) (N : ℕ) :
    (pieceIndices A N : Set ℕ).PairwiseDisjoint (piece A) := by
  intro i _ j _ hne
  apply disjoint_left.mpr
  intro p hp hq
  have hi := (mem_filter.mp hp).2
  have hj := (mem_filter.mp hq).2
  rcases lt_or_gt_of_ne hne with he | he
  · exact hj.1.not_ge (hi.2.trans (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) he))
  · exact hi.1.not_ge (hj.2.trans (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) he))

private theorem piece_convex {Y j n a b q : ℕ} (ha : a ∈ piece (dyadicBand Y j) n)
    (hb : b ∈ piece (dyadicBand Y j) n)
    (hq : q.Prime) (hl : a ≤ q) (hu : q ≤ b) : q ∈ piece (dyadicBand Y j) n := by
  obtain ⟨ha',ha₀,_⟩ := mem_filter.mp ha
  obtain ⟨hb',_,hb₁⟩ := mem_filter.mp hb
  have hlo := (mem_filter.mp ha').2.2.1.trans_le (log_le_log
    (by exact_mod_cast (band_prime ha').pos) (by exact_mod_cast hl : (a:ℝ) ≤ q))
  have hhi := (log_le_log (by exact_mod_cast hq.pos : (0:ℝ) < q) (by exact_mod_cast hu : (q:ℝ) ≤ b)).trans
    (mem_filter.mp hb').2.2.2
  have hY := (mem_Icc.mp (mem_filter.mp hb').1).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.pos,hu.trans hY⟩, hq,hlo,hhi⟩,
    ha₀.trans_le hl,hu.trans hb₁⟩

theorem piece_interval {Y j n : ℕ} (h : (piece (dyadicBand Y j) n).Nonempty) :
    ∃ l u, u ≤ 2 * 2^n ∧ piece (dyadicBand Y j) n = primeSlice l u := by
  let T := piece (dyadicBand Y j) n
  have ha := T.min'_mem h
  have hb := T.max'_mem h
  have hp := (band_prime (mem_filter.mp ha).1).two_le
  refine ⟨T.min' h - 1,T.max' h,(mem_filter.mp hb).2.2,?_⟩
  ext q
  constructor
  · intro hq
    have hu := min'_le T q hq
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,le_max' T q hq⟩,band_prime (mem_filter.mp hq).1⟩
  · intro hq
    obtain ⟨hh, hpr⟩ := mem_filter.mp hq
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hh
    exact piece_convex ha hb hpr (by omega) hu

def bandDivision {Y j N X w k : ℕ} {s : ℤ} {B : ℝ} (hY : Y ≤ 2^N)
    (hw : log w ≤ (2:ℝ)^j) (hB : 0 ≤ B)
    (hBV : ∀ n < N, (piece (dyadicBand Y j) n).Nonempty → PrefixBV s (2^n) (w^k) B) :
    Division (dyadicBand Y j) ℕ s X w k B where
  pieces := pieceIndices (dyadicBand Y j) N
  select := piece (dyadicBand Y j)
  base := fun n => 2^n
  cover := pieces_cover _ fun _ hp => ⟨(band_prime hp).one_lt,
    (mem_Icc.mp (mem_filter.mp hp).1).2.trans hY⟩
  disjoint := pieces_disjoint _ _
  positive := fun _ _ => by positivity
  prime := fun _ _ _ hp =>
    ⟨band_prime (mem_filter.mp hp).1,band_lower (mem_filter.mp hp).1 hw,(mem_filter.mp hp).2⟩
  bv := by
    intro n hn
    obtain ⟨hi,hne⟩ := mem_filter.mp hn
    obtain ⟨l,u,hu,he⟩ := piece_interval hne
    rw [he]
    exact (hBV n (mem_range.mp hi) hne).maximal hu hB X

end BeyondBox.MarkedComparison
