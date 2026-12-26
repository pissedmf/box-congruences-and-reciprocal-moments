module

public import BeyondBox.Strips.Both

/-!
# Uniform comparison with growing aspect ratio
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

variable {η z x y a b' : ℝ}

def maxSize (A B c : ℝ) := max 1 (max c (max (exp A) (exp B)))

theorem size_ready (A B c : ℝ) :
    let C := maxSize A B c
    1 ≤ C ∧ c ≤ C ∧ ∀ᶠ X : ℝ in atTop, Fits C (time X) A B ∧ C ≤ exp (time X) ∧ C ≤ X := by
  intro C
  have ha : exp A ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hb : exp B ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  refine ⟨le_max_left _ _,le_max_of_le_right (le_max_left _ _),?_⟩
  exact (late.eventually (fit A B ha hb)).and
    (((tendsto_exp_atTop.comp late).eventually (eventually_ge_atTop C)).and (eventually_ge_atTop C))

theorem compare_uniform (mt : Mertens) (a : Tail.Mean) (s : Shiu) (e : Loss δ ε)
    (hc : 0 < c) (A B : ℝ) (he : 0 < η) (hz : 0 < Z) :
    ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → ∀ H, Allowed ε X H → ∀ u,
      amount r u c X H A B ≤
        amount r u c X H (A+η-shiftSize (time X)) (B+η+shiftSize (time X)) + Z ∧
      amount r u c X H (A-shiftSize (time X)) (B+shiftSize (time X)) ≤
        amount r u c X H (A+η) (B+η) + Z := by
  let C := maxSize A B c
  obtain ⟨hC,hu,hs⟩ := size_ready A B c
  obtain ⟨W,hW,hw⟩ := s
  obtain ⟨n,hn⟩ := partitions e.ep e.tiny
  obtain ⟨K,hK,hk⟩ := rows mt a (show 1 ≤ 3*C by unfold C; linarith) e
  obtain ⟨Y,_,hy⟩ := Partition.compare mt he (A-B)
  have ht := (drift_zero (coeff C) Y e.ep n).add (tends_zero C K W e.ep n)
  rw [add_zero] at ht
  filter_upwards [hs,hn,hk,scales e.ep e.tiny,late.eventually (ht.eventually (gt_mem_nhds hz)),
    depth_small e] with X hf hn hk h ht hd
  intro r hr H hh u
  obtain ⟨f,hw',hc'⟩ := hf
  obtain ⟨l⟩ := hn
  let M := sample r u (c/H) X (exp (A+B))
  have g : Setup C X (time X) H ε K c u r M :=
    ⟨h,hh.1,hh.2,hC,hc,hu,hK,hk r hr H hh.1 hh.2,fun _ h => (mem_filter.mp h).2⟩
  have hm : Distributed (coeff C) X H (time X) ε M :=
    distributed h hC hc' hd hr (by linarith [e.small]) hh.1 g.up hc hu
      (exp_pos _).le f.area u
  exact both mt hw hW g hw' l hm f rfl he
    (hy l g.big (coeff_pos g.cp').le g.xp.le g.hp hm A B rfl _
      ((shift_le g.big).trans (by linarith [g.big]))) ht

theorem long_uniform (mt : Mertens) (a : Tail.Mean) (e : Loss δ ε)
    (hc : 0 < c) (A B : ℝ) (hz : 0 < Z) :
    ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → ∀ H, Allowed ε X H → ∀ u,
      |amount r u c X H (A-shiftSize (time X)) (B+shiftSize (time X)) - c*exp (A+B)| < Z := by
  let C := maxSize A B c
  obtain ⟨hC,hu,hs⟩ := size_ready A B c
  obtain ⟨K,_,hk⟩ := rows mt a (show 1 ≤ 3*C by unfold C; linarith) e
  filter_upwards [hs,hk,scales e.ep e.tiny,late.eventually
    ((long_zero C K c e.ep).eventually (gt_mem_nhds hz))] with X hf hk h ht
  intro r hr H hh u
  exact lt_of_le_of_lt (long_bound h (hk r hr H hh.1 hh.2)
    (zero_lt_one.trans_le hh.1) hh.2 hc hu hf.1 u) ht

end Thin

end BeyondBox.Pairs
