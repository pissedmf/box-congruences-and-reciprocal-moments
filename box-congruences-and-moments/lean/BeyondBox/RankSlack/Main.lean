module

public import BeyondBox.RankSlack.Cover
public import BeyondBox.RankStrata.Discrete
public import BeyondBox.GranvilleCount.Inputs
public import BeyondBox.TwistParameters.Reduction

/-!
# The fixed-rank slack window with an actual primitive parameter domain
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RankSlack

open BeyondBox.GranvilleCount BeyondBox.TwistParameters

open Polynomial OAI.NumberTheory.Vojta Filter

variable {f : ℤ[X]} {n : ℕ} {positive : Bool}
    {accepted : ℝ → Finset (Binary.Domain n f.coeff positive)}
    {I : Type} {u : Binary.Domain n f.coeff positive → I → ℝ}
    {β c m B : ℝ} {bad : Finset (Binary.Domain n f.coeff positive)}

/-- A strictly slack tuple controls the entire union of height tests.
The only lattice input is the ordinary translate estimate for a
two-parameter semialgebraic family. -/
theorem slack (hn : 6 ≤ n) (hd : f.natDegree ≤ n) (hd' : n ≤ f.natDegree+1)
    (hs : (complexPoly f).Separable)
    (hpos : positive = true → ∃ z, 0 < realForm f n z)
    (bw : BW f n positive) (M : Binary.Models n f.coeff positive)
    (v : TruncatedHeightInequality) (hb : 0 < β) (hβ : β*(n:ℝ)=2)
    (hm : 0 < m) (hc : m*β < 4*c)
    (valid : ∀ X, ∀ w ∈ accepted X, (Binary.conditional hn M v).form.twist w ≤ X)
    (upper : ∀ w i, 2*u w i ≤ m*Real.log (Binary.H w)+B)
    (sufficient : ∀ X w, w ∉ bad → (Binary.conditional hn M v).form.twist w ≤ X →
      (∀ i, u w i ≤ c*Real.log X) → w ∈ accepted X) :
    Reduction accepted Binary.H β := by
  have h := regular_form (complex_simple hs).source hd hd' (real_separable hs)
  have hv := full_pos h hn hpos
  obtain ⟨C,hC⟩ := control h hn positive
  let R := RankStrata.make hd hd' (complex_simple hs)
  let D := strata R hn hv hC
  obtain ⟨K,hK,hcov⟩ := cover hn hd h bw R M v hb hβ
  refine Reduction.slack (F := (Binary.conditional hn M v).form)
    (c := c) (u := u) {
      m := m
      B := B
      C := K
      volume := full (realForm f n) positive
      bad := bad
      strata := D
      exponent := hb
      transition := hβ
      degree := hm
      slack := hc
      cost := hK
      high := Binary.high hn M v
      valid := valid
      upper := upper
      sufficient := sufficient
      full := fun _ => rfl
      regions := ?_
    } rfl
  intro δ hδ _
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
  have hcap : C ≤ D.cap := le_max_right _ _
  have hL : 0 < X ^ δ := Real.rpow_pos_of_pos (one_pos.trans_le hX) _
  exact ⟨scaled (realForm f n) positive n (X^δ),
    fun _ ht => (scaled_bounds hC hcap hL ht).1,
    fun _ ht => (scaled_bounds hC hcap hL ht).2,
    hcov δ hδ X hX⟩

end BeyondBox.RankSlack
