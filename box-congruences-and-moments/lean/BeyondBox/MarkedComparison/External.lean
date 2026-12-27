module

public import BeyondBox.MarkedComparison.Geometry
public import BeyondBox.MarkedComparison.Distribution
public import BeyondBox.MarkedComparison.SavingEndpoint

/-!
# The complete per-chart reduction to external estimates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Real

variable {ι κ ζ γ : Type*} [Fintype ι] [Fintype κ]

namespace Chart

/-- Parameters of the external estimates. The prime theorem is uniform
for any allowed start, and the distribution theorem only sees ordinary
classes in prime prefixes. -/
structure External {T : Chart ι κ ζ γ} {s : ℤ} {X w : ℕ}
    (G : T.Geometry s X w) (P : ℝ) where
  θ : ℝ
  κ₀ : ℝ
  C : ℝ
  B : ℝ
  start : ℝ
  order : ℕ
  rate : ℝ
  err : ℕ → ℝ
  pos : 0 < P
  base : 1 ≤ start
  level : 1 < w^order
  lower : ∀ i, start ≤ (2:ℝ)^(G.j i)
  admissible : ∀ x ∈ starts G.origin G.windows,
    C * log (log x) ≤ start ∧ 16 * start ≤ (log x)^κ₀ ∧
    (log x)^B ≤ (w:ℝ) ∧ (w:ℝ) ≤ exp ((log x)^(1-κ₀)) ∧
    exp ((log x)^θ) ≤ G.Y ∧ ∀ i, (2:ℝ)^(G.j i+1) ≤ (log x)^θ
  prime : ∀ x ∈ starts G.origin G.windows,
    Published (Option ι) s x θ κ₀ C B (rate * x) (Fintype.card (Option ι))
  bv : ∀ n ∈ G.indices, Distribution (2^n) (w^order) (err n)
  budget : ∀ n ∈ G.indices,
    (1 + 4 * (1 + 4 * log (w^order : ℕ)) * (1 + log (w^order : ℕ))) * err n ≤
      (((2^n : ℕ):ℝ)*(1/P)/2)*log 2

namespace External

variable {T : Chart ι κ ζ γ} {s : ℤ} {X w : ℕ}
  {G : T.Geometry s X w} {P J : ℝ} (A : External G P)

theorem unrestricted {x : ℝ} (hx : x ∈ starts G.origin G.windows) :
    Hughes T.H T.multipliers (windowGap s x (primeGap s w)) (A.rate * x) := by
  obtain ⟨hC,hk,hw,hw',hY,ht⟩ := A.admissible _ hx
  unfold multipliers
  rw [G.band]
  exact published_to_dyadic (A.prime _ hx) rfl T.hpos A.base G.small_residue
    G.distinct G.congruent A.lower ht hC hk hw hw' hY

def rawDivision : Division (dyadicBand G.Y (G.j none)) ℕ s X w A.order (1/P) := by
  have hp := A.pos
  refine bandDivision G.hY (G.above none) (by positivity) ?_
  intro n hn hh
  have hi : n ∈ G.indices := mem_filter.mpr ⟨mem_range.mpr hn,hh⟩
  exact (A.bv n hi).prefixes s A.level (A.budget n hi)

def division : Division (T.P none) ℕ s X w A.order (1/P) where
  pieces := A.rawDivision.pieces
  select := A.rawDivision.select
  base := A.rawDivision.base
  cover := (congrFun G.band none).trans A.rawDivision.cover
  disjoint := A.rawDivision.disjoint
  positive := A.rawDivision.positive
  prime := A.rawDivision.prime
  bv := A.rawDivision.bv

theorem division_card : A.division.pieces.card ≤ G.divisions := G.indices_le

def inputs : T.Inputs s X w where
  order := A.order
  cells := G.F
  trunc := P
  bvUnit := 1/P
  shifts := starts G.origin G.windows
  err := fun x => A.rate * x
  hF := G.hF
  hA := A.pos
  hU := by have := A.pos; positivity
  hC := G.hC
  hX := G.products
  hc := G.hc
  dyadicUpper := starts_upper G.base_pos G.upper
  dyadicDisjoint := starts_disjoint s G.base_pos
  cover := fun z hz c hc p hp => starts_cover (G.range z hz c hc p hp)
  hughes := fun _ hx => A.unrestricted hx
  subdivision := A.division

structure Precision (J : ℝ) : Prop where
  cells : G.F ≤ J
  period : 1 + log (MarkedComparison.period (Fintype.card (Option ι)) X) ≤ J
  pieces : (G.divisions:ℝ) ≤ J
  nonneg : 0 ≤ A.rate
  prime : A.rate * (G.origin * 2^G.windows) ≤ X / P^2
  factorial : (4 * (1 + 4 * log w)) ^ 4 / 2^A.order ≤ 1/P

theorem bounds (h : A.Precision J) (hw : 1 < w) : Bounds A.inputs P J where
  hA := rfl
  cells := h.cells
  period := h.period
  hughes := (starts_sum (E := fun x => A.rate * x) (n := G.windows) G.base_pos h.nonneg (fun _ _ => le_rfl)).trans h.prime
  pieces := (Nat.cast_le.mpr A.division_card).trans h.pieces
  bv := le_rfl
  factorial := (div_le_div_of_nonneg_right (pow_le_pow_left₀ (cramer_nonneg small_prime)
    (cramer_le hw) 4) (by positivity)).trans h.factorial
  rest := G.others

end External
end Chart

end BeyondBox.MarkedComparison
