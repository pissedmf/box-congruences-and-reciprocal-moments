module

public import BeyondBox.Adaptive.Partition

/-!
# A fixed number of classes suffices as the scale grows
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

open BeyondBox.Pairs.Dilation (sample tile)
open scoped Topology

variable {c u F Z Y q : ℝ} {S T E M : Finset ℕ} {w m d : ℕ}
  {L : Finset (ℕ × ℕ)}

open PrimeSum Buckets
open scoped ContDiff

theorem partition (g : Scale ε X J) (hn : 2500/ε < (n:ℝ))
    (h₀ : log (start ε J) ≤ base ε J) (h₁ : 40000000000 ≤ base ε J) :
    Nonempty (Partition ε J n) := by
  let a := log (start ε J)
  let b := (1-4*ε)*J
  let d := (b-a)/n
  let y (i : ℕ) := a + d*i
  have ht := g.ep
  have hp : (0:ℝ) < n := lt_trans (by positivity) hn
  have hu : 0 < start ε J := by linarith [g.lo]
  have ha : 0 ≤ a := log_nonneg (by linarith [g.lo])
  have hb : a ≤ b := (log_le_iff_le_exp hu).mpr g.upper
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hb) hp.le
  have he : b ≤ J := by unfold b; nlinarith [g.jp,g.ep]
  have hh : d ≤ base ε J := by
    rw [base]
    apply (div_le_iff₀ hp).mpr
    have h : 2500 ≤ (n:ℝ)*ε := ((div_lt_iff₀ ht).mp hn).le
    linarith [mul_le_mul_of_nonneg_right h g.jp.le]
  have hm : Monotone y := by intro x z hx; unfold y; gcongr
  have hz : y 0 = a := by simp [y]
  have hy : y n = b := by unfold y d; rw [div_mul_cancel₀ _ hp.ne']; ring
  have cut (i : Fin n) : ∃ l : Slice ε J, l.y = y i ∧ l.z = y (i+1:ℕ) := by
    let z := y (i+1:ℕ)
    have hZ : z ≤ b := (hm (show (i:ℕ)+1 ≤ n by omega)).trans_eq hy
    have hL : base ε J ≤ (J-z)/10000 := by
      unfold b at hZ; unfold base; linarith
    have he : z-y i = d := by unfold z y; rw [Nat.cast_succ]; ring
    refine ⟨⟨y i,z,(J-z)/10000,g.lo,?_,hm (Nat.le_succ _),hZ,he.le.trans (hh.trans hL),
      by ring,h₀.trans hL,h₁.trans hL⟩,rfl,rfl⟩
    exact hz.symm.le.trans (hm (Nat.zero_le _))
  choose l hl hr using cut
  exact form_partition hm (by rw [hz]; exact exp_log hu) (by rw [hy]; rfl) l hl hr

theorem partitions (he : 0 < ε) (hu : ε ≤ 1/100) :
    ∃ n : ℕ, ∀ᶠ X : ℝ in atTop, Nonempty (Partition ε (time X) n) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2500/ε)
  have hp : 0 < ε/2500 := by positivity
  have ht : Tendsto (fun X => base ε (time X)) atTop atTop := late.const_mul_atTop hp
  refine ⟨n,?_⟩
  filter_upwards [scales he hu,ht.eventually (eventually_ge_atTop (40000000000:ℝ)),
    late.eventually (absorb (c:=100/ε) hp zero_lt_one)] with X g h ht'
  refine partition g hn ?_ h
  rw [log_le_iff_le_exp (by linarith [g.lo] : 0 < start ε (time X))]
  simpa only [one_mul,base,start] using ht'

end Thin

end BeyondBox.Pairs
