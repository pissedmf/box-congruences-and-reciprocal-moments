module

public import BeyondBox.RankGrid.Shapes
public import BeyondBox.RankGrid.Resolution

/-!
# Fixed presentations of the binding chart and its sample map
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter MeasureTheory BeyondBox.TwistParameters BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.RankGrid

abbrev Params (f : ℤ[X]) (n : ℕ) (positive : Bool) := Binary.Domain n f.coeff positive

abbrev Density (f : ℤ[X]) (n : ℕ) (positive : Bool) :=
  RadicalBound.Density (Binary.H (n := n) (a := f.coeff) (positive := positive))
    Binary.F n 2

abbrev base {f : ℤ[X]} {n : ℕ} {positive : Bool} (hn : 6 ≤ n) (p : Density f n positive) :=
  (Binary.arithmetic hn p).form

variable {A U J I : Type} [MeasurableSpace A] [MeasurableSpace U] [Fintype I]
  [Fintype J] [Nonempty J] {f : ℤ[X]} {n : ℕ} {positive : Bool}
  {hn : 6 ≤ n} {p : Density f n positive} {D : Degrees J I}
  {accepted : ℝ → Finset (Params f n positive)}
  {points : Params f n positive → J → I → ℝ} {c β : ℝ}
  {B : Binding (A × U) (base hn p) D accepted points c β}
  {S : Binding.Samples B} {ν : Measure U} {R : Local ν}
  {σ : Measure A} {limit : ℕ → A → ℝ}

/-- These data involve the fixed geometric chart and its local sample scheme.
Neither the square-part sieve nor the truncation scale X occurs in the fields. -/
structure Presentation (R : Local ν) (S : Binding.Samples B) (σ : Measure A)
    (limit : ℕ → A → ℝ) where
  G : Angular σ
  bad : Finset ℕ
  bases : ∀ l ∈ bad, 1 < l
  radial : ∀ v, Real.exp (B.x v) = rho (embed v.val)
  real_dir : ∀ v, (B.phase v).1 = G.angle (embed v.val)
  local_dir : ∀ v q, 0 < q → R.code q (B.phase v).2 = reduce q v.val
  ceiling : Ceiling G f n positive (β*(n:ℝ) = 2) S.disk limit
  rep : ∀ L : ℝ, ℕ → Residue (localMod bad L) → A × U
  sample : ∀ L : ℝ, 1 ≤ L → ∀ a u,
    S.sample L (a,u) = rep L (G.label L a) (R.code (localMod bad L) u)

namespace Presentation

variable (P : Presentation R S σ limit) {L : ℝ} {q : ℕ}

def radius (L : ℝ) (b : Bool) (q : ℕ) (i : ℕ × Residue q) :=
  Polar.edge b (S.margin L) (B.radius (P.rep L i.1 (reduce (localMod P.bad L) (repr i.2))))

theorem radius_bounds (hL : 1 ≤ L) (b : Bool) (i : ℕ × Residue q) :
    0 ≤ P.radius L b q i ∧ P.radius L b q i ≤ S.disk := by
  have h := B.bounds (P.rep L i.1 (reduce (localMod P.bad L) (repr i.2)))
  have hp := (Real.exp_pos _).le.trans h.1
  have he := S.error
  have hl := zero_le_one.trans hL
  have h1 := Real.one_le_rpow hL S.exponent.1.le
  have hm : S.margin L ≤ Real.exp B.B * S.E := by
    unfold Binding.Samples.margin
    rw [Real.rpow_neg hl, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (div_le_self he h1) (Real.exp_pos _).le
  have hn : 0 ≤ S.margin L := by unfold Binding.Samples.margin; positivity
  unfold radius Polar.edge Binding.Samples.disk
  split
  · exact ⟨by positivity, add_le_add h.2 hm⟩
  · exact ⟨le_max_left _ _, max_le (by positivity) (by linarith [h.2])⟩

theorem bracket [NeZero q] (hL : 1 ≤ L) (b : Bool) (hm : localMod P.bad L ∣ q)
    {i : ℕ × Residue q} {a : A} {u : U} (hi : P.G.label L a = i.1) (hu : R.code q u = i.2) :
    S.bracket L b (a,u) = P.radius L b q i := by
  rw [Binding.Samples.bracket,P.sample L hL a u,hi,radius,R.refine_code hm hu]

include P in
theorem bracket_measurable (hL : 1 ≤ L) (b : Bool) : Measurable (S.bracket L b) := by
  let m := localMod P.bad L
  have hm : 0 < m := (localMod_bounds P.bases hL).1
  let : NeZero m := ⟨hm.ne'⟩
  let c (x : A × U) := (P.G.label L x.1, R.code m x.2)
  have hc (i : ℕ × Residue m) : MeasurableSet {x | c x = i} := by
    have he : {x | c x = i} = P.G.sector L i.1 ×ˢ R.cyl m i.2 := by
      ext x
      simp only [Set.mem_ofPred_eq,c,Prod.ext_iff,Set.mem_prod,Angular.sector,Local.cyl]
    rw [he]
    exact (P.G.measurable L hL _).prod (R.meas m hm _)
  intro E _
  have he : S.bracket L b ⁻¹' E =
      ⋃ i : ℕ × Residue m, if P.radius L b m i ∈ E then {x | c x = i} else ∅ := by
    ext x
    have hb : S.bracket L b x = P.radius L b m (c x) :=
      P.bracket hL b (dvd_refl m) rfl rfl
    rw [Set.mem_preimage,hb,Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨c x,by rw [ite_eq_left h]; rfl⟩
    rintro ⟨i,hi⟩
    split at hi
    · have hi' : c x = i := hi
      rwa [hi']
    exact False.elim hi
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  split
  · exact hc i
  exact MeasurableSet.empty

end Presentation

end BeyondBox.RankGrid
