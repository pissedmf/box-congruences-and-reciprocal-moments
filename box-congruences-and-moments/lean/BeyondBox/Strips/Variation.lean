module

public import BeyondBox.Strips.Sum

/-!
# Translation bounds for the retained potential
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

def bound (C K X H ε J : ℝ) (n : ℕ) :=
  n*(K*sieveConstant C*(X/H)*exp (-46*base ε J))

theorem control (mt : Mertens) (b : ℝ) (hc : HasCompactSupport f) (hd : ContDiff ℝ ∞ f) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε J X H C M n} (l : Partition ε J n),
      1 ≤ J → 0 ≤ C → 0 ≤ X → 0 < H → Distributed C X H J ε M →
      ∀ x, |l.potential M f (x+b) - l.potential M f x| ≤ bound C K X H ε J n := by
  let F (x : ℝ) : ℂ := f x
  have hF : HasCompactSupport F := hc.comp_left (g:=Complex.ofReal) (by simp)
  have hD : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hd
  obtain ⟨K,hK,hs⟩ := Slice.variation mt b hF hD
  refine ⟨K,hK,?_⟩
  intro ε J X H C M n l hj hC hx hp hm x
  rw [shift,← Real.norm_eq_abs,← Complex.norm_real,decompose]
  have he : (fun y => ((f (y+b)-f y:ℝ):ℂ)) = translate F b := by
    funext t; rw [Fourier.translate,Complex.ofReal_sub]
  simp only [he]
  refine (norm_sum_le _ _).trans ?_
  have hh (i : Fin n) (_ : i ∈ univ) := (norm_sum_le _ _).trans
    (hs (l.band i) hj hC hx hp hm x)
  refine (sum_le_sum hh).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,bound]

theorem telescope {p : ℝ → ℝ} (k : ℕ) (x : ℝ)
    (h : ∀ x, |p (x+1)-p x| ≤ K) : |p (x+k)-p x| ≤ k*K := by
  induction k with
  | zero => simp
  | succ i hi =>
    rw [Nat.cast_succ,← add_assoc,add_mul,one_mul,add_comm ((i:ℝ)*K)]
    exact (abs_sub_le _ _ _).trans (add_le_add (h _) hi)

theorem two_edges {p : ℝ → ℝ} (k : ℕ) (x y : ℝ)
    (ha : ∀ z, |p (z+1+1)-p (z+1) - (p (z+1)-p z)| ≤ A)
    (hb : ∀ z, |p (z+(y-x)+1)-p (z+(y-x)) - (p (z+1)-p z)| ≤ B) :
    |(p x + p y) - (p (x+k) + p (y-k))| ≤ k*(k*A+B) := by
  let f (t : ℝ) := p (t+1) - p t
  let g (t : ℝ) := p (x+t) - p (y-k+t)
  have h (t : ℝ) : |g (t+1) - g t| ≤ k*A+B := by
    have h₁ := telescope (p:=f) k (y-k+t) ha
    have h₂ := hb (x+t)
    rw [show y-k+t+k=y+t by ring] at h₁
    rw [show x+t+(y-x)=y+t by ring] at h₂
    have hh : g (t+1)-g t = f (x+t) - f (y-k+t) := by
      unfold g f
      rw [← add_assoc,← add_assoc]
      ring
    rw [hh,abs_sub_comm]
    exact (abs_sub_le _ (f (y+t)) _).trans (add_le_add (by rwa [abs_sub_comm]) h₂)
  have ht := telescope (p:=g) k 0 h
  unfold g at ht
  rw [zero_add,add_zero,add_zero,sub_add_cancel] at ht
  rw [← abs_neg,show -((p x+p y)-(p (x+k)+p (y-k))) =
    (p (x+k)-p y)-(p x-p (y-k)) by ring]
  exact ht
end Partition

end Thin

end BeyondBox.Pairs
