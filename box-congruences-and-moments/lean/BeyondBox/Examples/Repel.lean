module

public import BeyondBox.Examples.Bracket

/-!
# Uniform retreat from rational approximations at the cubic scale
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

open Hyperbola

namespace Examples

variable {f : ℕ → ℚ} {β : ℝ}

def Repels (α : ℝ) :=
  ∀ K : ℝ, 0 < K → ∀ᶠ m : ℕ in atTop, ∀ b : ℤ, K < (m:ℝ)^2*|m*α-b|

def Slow (f : ℕ → ℚ) :=
  ∀ K : ℝ, 0 < K → ∀ᶠ n in atTop, K*Q f (n+1) < Q f n^2

def Quiet (f : ℕ → ℚ) :=
  ∀ K : ℝ, 0 < K → ∀ᶠ n in atTop, K*g (f n).den^3*Q f (n+1) < Q f n^2

theorem Quiet.slow (h : Quiet f) : Slow f := by
  intro K hK
  filter_upwards [h K hK] with n hn
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hK.le (one_le_pow₀ (gone (f n).den_pos))) (qpos _ _).le) hn

theorem Chain.repels (h : Chain f) (ha : tracks α f) (hu : Slow f) : Repels α := by
  intro K hK
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hu (32*K) (by positivity))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Q f k)),
    eventually_gt_atTop (0:ℕ)] with m hm hr
  intro b
  have hm' : Q f k ≤ (m:ℝ) := hm
  obtain ⟨n,hn,hs,hl⟩ := h.bracket (m:=m) (by linarith [qpos f k])
  apply lt_of_mul_lt_mul_left _ (qpos f (n+1)).le
  linarith only [hk n hn,h.control ha hr hs hl b]

theorem Repels.irrational (h : Repels α) : Irrational α := by
  rintro ⟨r,rfl⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp (h 1 one_pos)
  have hp := r.den_pos
  have hi := hm (m*r.den) (Nat.le_mul_of_pos_right _ hp) (m*r.num)
  rw [Rat.cast_def,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,
    mul_assoc, mul_div_cancel₀ _ (by positivity),sub_self,abs_zero,mul_zero] at hi
  exact one_pos.not_gt hi

theorem Chain.regular (h : Chain f) (ha : tracks α f) (hu : Quiet f) : Regular α := by
  intro K hK
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hu (32*K) (by positivity))
  filter_upwards [Endpoint.large.eventually (eventually_ge_atTop (Q f k)),
    mild (by positivity : (0:ℝ)<8*K)] with r hr ht
  have hm : Q f k ≤ r.den := hr
  obtain ⟨n,hn,hs,hl⟩ := h.bracket (m:=r.den) (by linarith [qpos f k])
  by_cases he : f n = r
  · have hi := h.control ha r.den_pos hs hl r.num
    rw [mul_comm (r.den:ℝ) α,← Drift.severity_rewrite] at hi
    have hg := hk n hn
    rw [he] at hg
    apply lt_of_mul_lt_mul_left _ (qpos f (n+1)).le
    linarith only [hi,hg]
  have hg : (f n:ℝ) ≠ (r.num:ℝ)/r.den := by rwa [← Rat.cast_def,Ne,Rat.cast_inj]
  have hi := off_chain ha r.den_pos hs hl hg
  rw [mul_comm (r.den:ℝ) α,← Drift.severity_rewrite] at hi
  linarith only [hi,ht]

end Examples

end Endpoint

end BeyondBox.Pairs
