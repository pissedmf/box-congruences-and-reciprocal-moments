module

public import BeyondBox.Geometry.Converse
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Discrete covolumes of saturated scaled sections
-/

@[expose] public section

noncomputable section

open Finset Module MeasureTheory ZSpan
open scoped Classical

namespace BeyondBox.ArithmeticChart


open scoped RealInnerProductSpace

theorem gram_covolume {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype I] [DecidableEq I]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis I ℤ L) (u : OrthonormalBasis I ℝ V) :
    (ZLattice.covolume L volume)^2 = (Matrix.gram ℝ (fun i => (b i : V))).det := by
  have hv : volume.real (fundamentalDomain u.toBasis) = 1 := by
    rw [measureReal_congr (fundamentalDomain_ae_parallelepiped u.toBasis volume),
      measureReal_def]
    change (volume (parallelepiped ℝ u)).toReal = 1
    rw [u.volume_parallelepiped,ENNReal.toReal_one]
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume b u.toBasis,hv,mul_one,sq_abs,
    Matrix.gram_eq_conjTranspose_mul u,Matrix.det_mul,Matrix.det_conjTranspose,
    star_trivial,pow_two,Basis.det_apply]
  have he : u.toBasis.toMatrix (((↑) : L → V) ∘ b) =
      Matrix.of (fun i j => u.repr (b j : V) i) := by
    ext i j
    exact u.coe_toBasis_repr_apply _ _
  rw [he]

variable {ι : Type*} [Fintype ι] (h : Widths ι) (U : Submodule ℝ (Space ι))

def sideProduct (h : Widths ι) : ℕ := ∏ i, h.side i

theorem denominator_pos : 0 < sideProduct h := prod_pos fun i _ => h.pos i

theorem clear_digit (v : h.lattice U) (i : ι) :
    ∃ n : ℤ, (sideProduct h : ℝ) * (v.val.val i) = n := by
  obtain ⟨r,hr⟩ : h.side i ∣ sideProduct h := dvd_prod_of_mem _ (mem_univ i)
  refine ⟨(r:ℤ) * h.digits U v i,?_⟩
  rw [← h.scale_digits U v,h.scale_apply,hr,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  field_simp [(h.positive i).ne']

theorem clear_inner (v w : h.lattice U) :
    ∃ n : ℤ, (sideProduct h : ℝ)^2 * ⟪(v:U),(w:U)⟫ = n := by
  choose x hx using clear_digit h U v
  choose y hy using clear_digit h U w
  refine ⟨∑ i, y i * x i,?_⟩
  change (sideProduct h : ℝ)^2 * ⟪v.val.val,w.val.val⟫ = _
  rw [PiLp.inner_apply,mul_sum,Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul,← hx,← hy,Real.inner_apply]
  ring

theorem clear_gram {I : Type*} [Fintype I] [DecidableEq I] (b : Basis I ℤ (h.lattice U)) :
    ∃ n : ℤ, ((sideProduct h : ℝ)^2)^Fintype.card I *
      (Matrix.gram ℝ fun i => (b i : U)).det = n := by
  choose z hz using (fun i j => clear_inner h U (b i) (b j))
  let M := Matrix.of z
  have hm : (sideProduct h : ℝ)^2 • (Matrix.gram ℝ fun i => (b i : U)) =
      M.map (Int.cast : ℤ → ℝ) := by
    ext i j
    exact hz i j
  exact ⟨M.det,by rw [← Matrix.det_smul,hm,Int.cast_det]⟩

/-- A single integer clears the squared covolumes at every rank. -/
theorem discrete_covolumes [IsZLattice ℝ (h.lattice U)] :
    ∃ n : ℕ, ((sideProduct h : ℝ)^2)^Fintype.card ι *
        (ZLattice.covolume (h.lattice U) volume)^2 = n := by
  let b := (finBasis ℤ (h.lattice U)).reindex (finCongr (ZLattice.rank ℝ (h.lattice U)))
  let u := stdOrthonormalBasis ℝ U
  obtain ⟨z,hz⟩ := clear_gram h U b
  rw [Fintype.card_fin,← gram_covolume _ b u] at hz
  have hr : finrank ℝ U ≤ Fintype.card ι := by
    simpa [Space] using Submodule.finrank_le U
  let r := Fintype.card ι - finrank ℝ U
  have he : Fintype.card ι = r + finrank ℝ U := (Nat.sub_add_cancel hr).symm
  refine ⟨(sideProduct h ^ 2)^r * z.natAbs,?_⟩
  have hz' : (z.natAbs:ℝ) = (z:ℝ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,
      abs_of_nonneg (show 0 ≤ (z:ℝ) by rw [← hz]; positivity)]
  rw [he,pow_add,mul_assoc,hz,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,hz']

end BeyondBox.ArithmeticChart
