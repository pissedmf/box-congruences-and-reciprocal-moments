module

public import BeyondBox.RankGrid.Construct

/-!
# Binding chart from fixed polar, local and canonical data
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter MeasureTheory BeyondBox.TwistParameters BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.RankGrid

variable {A U J I : Type} [MeasurableSpace A] [MeasurableSpace U] [Fintype I]
  [Fintype J] [Nonempty J] {f : ℤ[X]} {n : ℕ} {positive : Bool}
  {hn : 6 ≤ n} {p : Density f n positive} {D : Degrees J I}
  {accepted : ℝ → Finset (Params f n positive)}
  {points : Params f n positive → J → I → ℝ} {c β : ℝ}
  {B : Binding (A × U) (base hn p) D accepted points c β}
  {S : Binding.Samples B} {ν : Measure U} {R : Local ν}
  {σ : Measure A} {limit : ℕ → A → ℝ}


/-- The lattice grids are constructed from a fixed chart. The lattice input
counts all integer pairs in a single translate, without any sieve. -/
theorem grids (M : Binding.Model S) (R : Local ν) (σ : Measure A)
    [IsFiniteMeasure σ] [IsFiniteMeasure ν]
    (hμ : ∀ t, M.μ t = σ.prod (R.stratum f n t))
    (hZ : ∀ t x, M.Z t x = limit t x.1)
    (P : Presentation R S σ limit)
    (hd : f.natDegree ≤ n) (hd' : n ≤ f.natDegree + 1)
    (h : ComplexSimple f) (bw : BW f n) : Nonempty M.Grids := by
  obtain ⟨C,hC,hbw⟩ := bw
  let K := ∏ p ∈ P.bad, (p:ℝ)
  let C' := max C (P.G.H * K^2)
  have hC' : C ≤ C' := le_max_left _ _
  refine ⟨{
    r := P.bad.card
    K := K
    H := P.G.H
    C := C'
    modulus := prod_nonneg fun _ _ => Nat.cast_nonneg _
    sectors := P.G.nonneg
    cost := lt_of_lt_of_le (by norm_num) (hC.trans hC')
    combined := le_max_right _ _
    cells := ?_
  }⟩
  intro δ hdlt _
  have hb := (tendsto_rpow_atTop (by positivity : 0 < δ/4)).eventually
    (eventually_ge_atTop S.disk)
  filter_upwards [eventually_ge_atTop (1:ℝ), hb] with X h1 hx
  intro b e he
  have hX : 0 < X := zero_lt_one.trans_le h1
  have hL := Real.one_le_rpow h1 hdlt.le
  have hY : scale β X * S.disk ≤ X^(β/2+δ/4) := by
    rw [Real.rpow_add hX]
    exact mul_le_mul_of_nonneg_left hx (scale_pos _ hX).le
  let m := localMod P.bad (X^δ)
  have hm : 0 < m := (localMod_bounds P.bases hL).1
  have hp : 0 < e.1 * e.2 :=
    Nat.mul_pos (mem_Icc.mp (mem_product.mp he).1).1 (mem_Icc.mp (mem_product.mp he).2).1
  let q := m * (e.1 * e.2)^2
  let : NeZero q := ⟨(Nat.mul_pos hm (pow_pos hp 2)).ne'⟩
  obtain ⟨G,heq,hcard⟩ := P.construct (q:=q) (e:=e) M hμ hZ hd hd' h
    (hC.trans hC') (translate_max hbw hC') hX hL (dvd_mul_right _ _)
    hp (dvd_mul_left _ _) hY b
  exact ⟨G,m,heq,(localMod_bounds P.bases hL).2,hcard⟩

end BeyondBox.RankGrid
