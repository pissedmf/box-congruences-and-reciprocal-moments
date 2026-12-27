module

public import BeyondBox.RankAssembly.Binding
public import BeyondBox.RankAssembly.Ceiling
public import BeyondBox.RankAssembly.Model

/-!
# The geometric phase data for a binding packet
-/

@[expose] public section

noncomputable section

open Finset Real MeasureTheory BeyondBox.TwistRank BeyondBox.TwistParameters BeyondBox.GranvilleCount BeyondBox.RankGrid
open scoped Classical

namespace BeyondBox.RankAssembly.Packet

variable {E : Cubic} {r : ℕ} {pos : Bool} {K A : Type}
    {L : Charts E r pos K A} {c : ℝ} {s : Finset (Model E r pos)} {j : K × ℝ}
    (P : Packet L c s j)


variable [Nonempty P.J] {U Y W : Type} [Fintype W] [MeasurableSpace Y] [MeasurableSpace U]
    {σ : Measure Y} {ν : Measure U}
    {hL : L.shape = modelShape E r pos} {hc : 0 < c} {h : ¬ P.Slack}

/-- Coordinates for duplication, with one sample per angular and local cell.
The real form cutoff and its common positive sector are constructed below. -/
structure Cells (G : Angular σ) (R : Local ν)
    (T : LocalSystem (Y × U) W (P.degrees hL hc h) P.point) where
  directions : Directions G
  radial : ∀ w : P.V, exp (T.x w) = rho (embed w.val)
  real_dir : ∀ w : P.V, (T.phase w).1 = G.angle (embed w.val)
  local_dir : ∀ w : P.V, ∀ q, 0 < q → R.code q (T.phase w).2 = reduce q w.val
  bad : Finset ℕ
  bases : ∀ l ∈ bad, 1 < l
  rep : ∀ L : ℝ, ℕ → Residue (localMod bad L) → Y × U
  sample : ∀ L : ℝ, 1 ≤ L → ∀ a u,
    T.sample L (a,u) = rep L (G.label L a) (R.code (localMod bad L) u)

omit [Nonempty P.J] in
theorem regular : RegularForm (realForm P.f P.n) P.n :=
  regular_form (complex_simple P.simple).source P.lower P.upper (real_separable P.simple)

variable {G : Angular σ} {R : Local ν}
    {T : LocalSystem (Y × U) W (P.degrees hL hc h) P.point}

theorem presentation (C : P.Cells G R T) (hr : 2 ≤ r) (p : RankGrid.Density P.f P.n pos) :
    ∃ S : Binding.Samples (P.bound T C.radial hr p),
      ∃ Z : ℕ → Y → ℝ, Nonempty (Presentation R S σ Z) := by
  obtain ⟨S,hS⟩ := P.sampled T C.radial hr p
  have hD : 0 < S.disk := (exp_pos _).trans_le
    (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le S.error))
  have hn := P.six hr
  let Z := ceilingRadius C.directions P.f P.n pos (j.2*(P.n:ℝ) = 2) S.disk
  refine ⟨S,Z,⟨{
    G := G
    bad := C.bad
    bases := C.bases
    radial := C.radial
    real_dir := C.real_dir
    local_dir := C.local_dir
    ceiling := ceiling C.directions P.regular (by omega) hD.le
    rep := C.rep
    sample := ?_ }⟩⟩
  rw [hS]
  exact C.sample

variable [IsFiniteMeasure ν] [IsFiniteMeasure σ]

theorem polar_model (hr : 2 ≤ r) (p : RankGrid.Density P.f P.n pos)
    (C : P.Cells G R T) :
    ∃ S : Binding.Samples (P.bound T C.radial hr p), ∃ Z : ℕ → Y → ℝ,
      ∃ M : Binding.Model S, Nonempty (Presentation R S σ Z) ∧
        (∀ t, M.μ t = σ.prod (R.stratum P.f P.n t)) ∧
        ∀ t x, M.Z t x = Z t x.1 := by
  obtain ⟨S,Z,⟨Q⟩⟩ := P.presentation C hr p
  have hD : 0 < S.disk := (exp_pos _).trans_le
    (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le S.error))
  obtain ⟨H⟩ := sector_exists Q.ceiling P.regular (P.six hr) P.sign hD
  let M := model S (R.profile P.f P.n) P.lower P.upper (complex_simple P.simple)
    H Q.ceiling.meas Q.ceiling.nonneg (fun _ hL b => Q.bracket_measurable hL b)
  exact ⟨S,Z,M,⟨Q⟩,fun _ => rfl,fun _ _ => rfl⟩

end BeyondBox.RankAssembly.Packet
