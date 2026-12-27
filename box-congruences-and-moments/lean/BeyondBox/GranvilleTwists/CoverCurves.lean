module

public import BeyondBox.GranvilleTwists.CoverHeight
public import BeyondBox.GranvilleTwists.Finiteness

/-!
# Exceptional curves on the fixed double cover
-/

@[expose] public section

noncomputable section

open Polynomial Finset BeyondBox.RadicalBound
open scoped Classical

namespace BeyondBox.GranvilleTwists

variable {A : Type*} {R : Rate} {P : ℝ → A → Prop} {U V : Set A}

theorem CountBound.restrict (h : CountBound R P V)
    (hs : ∀ X : ℝ, 1 ≤ X → ∀ x ∈ U, P X x → x ∈ V) : CountBound R P U := by
  obtain ⟨a,C,hC,h⟩ := h
  refine ⟨a,C,hC,fun X hX S hS ↦ h X hX S fun x hx ↦ ?_⟩
  obtain ⟨hu,hp⟩ := hS x hx
  exact ⟨hs X hX x hu hp, hp⟩

variable {f : ℤ[X]} {k : ℕ}

/-- Data from a normalization and its two projections. A rational curve
without a point, intersections of conjugate components, and genus at
least two are covered by the finite case. The last case includes the
square identity in the function field, before any symmetry conclusion. -/
inductive Component (U : Set (RPair f k)) : Prop
  | finite (h : U.Finite)
  | left (x : RArg f (2*k)) (h : ∀ z ∈ U, z.1 = x)
  | right (y : RArg f (2*k)) (h : ∀ z ∈ U, z.2 = y)
  | rational (D : Parametrization U) (C : ℝ) (hc : 1 ≤ C)
      (h : ∀ z ∈ U, D.height z ^ D.degree ≤ C * pairHeight z)
  | elliptic (D : Lattice U) (C : ℝ) (hc : 0 ≤ C)
      (h : ∀ z ∈ U, D.height z ≤ C * (1 + Real.log (pairHeight z)))
  | graph (D : LiftedGraph f (2*k)) (h : ∀ z ∈ U, D.matrix.act z.1.val = z.2.val)

/-- The algebro-geometric decomposition of a fixed proper closed
exceptional locus and the arithmetic data on its components. -/
def Decomposition (Y : CoverHeights f k) : Prop :=
  ∀ E, Y.proper E → ∃ T : Finset (Set (RPair f k)),
    (∀ U ∈ T, Component U) ∧ ∀ w ∈ E, ∃ U ∈ T, w.val.1 ∈ U

def repeated (f : ℤ[X]) (k : ℕ) (hn : f.natDegree ≤ 2*k) (X : ℝ) (z : RPair f k) : Prop :=
  (rationalFamily f k hn).collision z ∧ pairHeight z ≤ X

theorem Component.linear {U : Set (RPair f k)} (hu : Component U)
    (hn : f.natDegree ≤ 2*k) (hf : Squarefree (rationalForm f))
    (hn' : 2*k ≤ f.natDegree + 1)
    (ht : FiniteTwists (rValue f (2*k))) (hH : ∀ x : RArg f (2*k), 1 ≤ rHeight x) :
    CountBound linearRate (repeated f k hn) U := by
  cases hu with
  | finite h => exact CountBound.finite h
  | left x h =>
    refine (CountBound.finite ((Set.finite_singleton x).prod (ht (kernel (rValue f (2*k) x))))).restrict ?_
    intro X _ z hz hp
    refine ⟨h z hz, ?_⟩
    change kernel (rValue f (2*k) z.2) = kernel (rValue f (2*k) x)
    rw [← h z hz]
    exact hp.1.1.symm
  | right y h =>
    refine (CountBound.finite ((ht (kernel (rValue f (2*k) y))).prod (Set.finite_singleton y))).restrict ?_
    intro X _ z hz hp
    refine ⟨?_, h z hz⟩
    change kernel (rValue f (2*k) z.1) = kernel (rValue f (2*k) y)
    rw [← h z hz]
    exact hp.1.1
  | rational D C hc h =>
    refine D.count hc ?_
    intro X _ z hz hp
    exact (h z hz).trans (mul_le_mul_of_nonneg_left hp.2 (zero_le_one.trans hc))
  | elliptic D C hc h =>
    refine (D.count hc ?_).linear
    intro X _ z hz hp
    have hpos : 0 < pairHeight z := zero_lt_one.trans_le ((hH z.1).trans (le_max_left _ _))
    exact (h z hz).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (Real.log_le_log hpos hp.2) _) hc)
  | graph D h =>
    refine (CountBound.finite Set.finite_empty).restrict ?_
    intro X _ z hz hp
    exact False.elim (D.excludes hf hn hn' (h z hz) hp.1)

/-- Every collision lifts to the fixed cover. The height argument
leaves only the finite list of curves and a finite set of bounded height.
Degree-one graphs and vertical or horizontal components have been
treated separately above. -/
theorem rational_collision (hn : f.natDegree ≤ 2*k) (hn' : 2*k ≤ f.natDegree + 1) (hk : 3 ≤ k)
    (hf : Squarefree (rationalForm f))
    (g : Growth rHeight (fun x ↦ (rValue f (2*k) x).natAbs) (2*k))
    (hd : Density rHeight (fun x ↦ (rValue f (2*k) x).natAbs) (2*k) 2)
    (hp : Pointwise rHeight (fun x ↦ (rValue f (2*k) x).natAbs) (2*k) 2)
    (Y : CoverHeights f k) (V : EmptyBoundary Y) (de : Decomposition Y) :
    CollisionBound 2 rHeight (rValue f (2*k)) (rationalFamily f k hn) := by
  obtain ⟨E,hE,B,hB⟩ := Y.bounded V hk g.one_le
  obtain ⟨T,hT,hcover⟩ := de E hE
  have ht := finite_twists g hd hp (by decide) (by omega)
  have hcurves := CountBound.family T id fun U hU ↦ (hT U hU).linear hn hf hn' ht g.one_le
  have hfin := finite_height g hd B
  have hfull : CountBound linearRate (repeated f k hn) Set.univ := by
    refine (hcurves.union (CountBound.finite (hfin.prod hfin))).restrict ?_
    intro X _ z _ hz
    have he : kernel (rValue f (2*k) z.1) = kernel (rValue f (2*k) z.2) := hz.1.1
    obtain ⟨t, ht⟩ := square_lift he
    let w : DoublePoint f k := ⟨(z,t),ht⟩
    by_cases hw : w ∈ E
    · obtain ⟨U,hU,hz⟩ := hcover w hw
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨U,hU,hz⟩)
    · exact Or.inr (max_le_iff.mp (hB w hw))
  obtain ⟨a,C,hC,h⟩ := hfull
  refine ⟨399/400,C,by norm_num,hC,?_⟩
  intro X hX S hS
  rw [show ((2:ℕ):ℝ)-399/400 = 1+1/400 by norm_num]
  refine h (X^(1+1/400:ℝ)) (Real.one_le_rpow hX (by norm_num)) S ?_
  intro z hz
  obtain ⟨hc, hx, hy⟩ := hS z hz
  exact ⟨Set.mem_univ _, hc, max_le hx.1 hy.1⟩

end BeyondBox.GranvilleTwists
