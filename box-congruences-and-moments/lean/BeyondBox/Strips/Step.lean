module

public import BeyondBox.Strips.Variation

/-!
# One smooth unit step suffices for both moving edges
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

open BeyondBox.Pairs.Dilation (coord)
open BeyondBox.Pairs.Fourier

variable {a x y z η : ℝ} {f g : ℝ → ℝ} {l : Partition ε J n}

namespace Partition

def wall (η x : ℝ) := smoothTransition (1-x/η)
def strip (η x : ℝ) := wall η (x+1) - wall η x

theorem wall_left (he : 0 < η) (hx : x ≤ 0) : wall η x = 1 :=
  smoothTransition.one_of_one_le (by linarith [div_nonpos_of_nonpos_of_nonneg hx he.le])

theorem wall_right (he : 0 < η) (hx : η ≤ x) : wall η x = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((one_le_div he).mpr hx))

theorem strip_compact (he : 0 < η) : HasCompactSupport (strip η) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-1:ℝ)) (b:=η))
  intro x hx
  rw [Function.mem_support,strip,sub_ne_zero] at hx
  constructor
  · by_contra! h
    exact hx ((wall_left he (by linarith)).trans (wall_left he (by linarith)).symm)
  by_contra! h
  exact hx ((wall_right he (by linarith)).trans (wall_right he (by linarith)).symm)

theorem strip_smooth (η : ℝ) : ContDiff ℝ ∞ (strip η) := by
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold strip wall
  fun_prop

def smooth (l : Partition ε J n) (M : Finset ℕ) (η X A B : ℝ) :=
  l.total M (fun i j => wall η (-log X-A+log i) + wall η (-log X-B+log j) - 1)

theorem representation (l : Partition ε J n) (M : Finset ℕ) (η X A B : ℝ) :
    l.smooth M η X A B =
    l.potential M (wall η) (-log X-A) + l.potential M (wall η) (-log X-B) -
    l.total M (fun _ _ => 1) := by
  unfold smooth potential
  rw [minus,plus,l.exchange M (fun i _ => wall η (-log X-B+log i))]

theorem strip_eq (l : Partition ε J n) (M : Finset ℕ) (η x : ℝ) :
    l.potential M (wall η) (x+1) - l.potential M (wall η) x =
    l.potential M (strip η) x := l.shift M _ _ _

def drift (C K ε J : ℝ) (n : ℕ) := J*(J+1)*n*K*sieveConstant C*exp (-46*base ε J)

theorem compare (mt : Mertens) (he : 0 < η) (a : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε J X H C M n} (l : Partition ε J n),
      1 ≤ J → 0 ≤ C → 0 ≤ X → 0 < H → Distributed C X H J ε M →
      ∀ A B, A-B=a → ∀ k : ℕ, (k:ℝ) ≤ J →
      |l.smooth M η X A B - l.smooth M η X (A-k) (B+k)| ≤
        (X/H)*drift C K ε J n := by
  obtain ⟨K,hK,hs⟩ := control mt 1 (strip_compact he) (strip_smooth _)
  obtain ⟨W,hW,ht⟩ := control mt a (strip_compact he) (strip_smooth _)
  refine ⟨K+W,by positivity,?_⟩
  intro ε J X H C M n l hj hC hx hp hm A B ha k hk
  have hl := two_edges (p:=l.potential M (wall η)) (A:=bound C K X H ε J n)
    (B:=bound C W X H ε J n) k (-log X-A) (-log X-B)
  have hh := hl (by
    intro z
    rw [strip_eq,strip_eq]
    exact hs l hj hC hx hp hm z) (by
    intro z
    rw [strip_eq,strip_eq,show -log X-B-(-log X-A)=a by linarith]
    exact ht l hj hC hx hp hm z)
  rw [representation,representation,sub_sub_sub_cancel_right,
    show -log X-(A-k) = -log X-A+k by ring,show -log X-(B+k) = -log X-B-k by ring]
  have hsc : 0 ≤ sieveConstant C := by unfold sieveConstant; positivity
  have hJ := zero_le_one.trans hj
  refine hh.trans ?_
  unfold bound drift
  refine le_trans (b:=J*(J*(n*(K*sieveConstant C*(X/H)*exp (-46*base ε J)))+
    n*(W*sieveConstant C*(X/H)*exp (-46*base ε J)))) (by gcongr) ?_
  linarith only [show 0 ≤ J*n*K*sieveConstant C*(X/H)*exp (-46*base ε J) by positivity,
    show 0 ≤ J*J*n*W*sieveConstant C*(X/H)*exp (-46*base ε J) by positivity]
end Partition

end Thin

end BeyondBox.Pairs
