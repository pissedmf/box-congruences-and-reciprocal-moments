module

public import BeyondBox.SupportModels.Generic

/-!
# Arithmetic conditions and diagonal lift
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

section Arithmetic

variable {I κ : Type*} [Fintype I] [Fintype κ] {S : Scale} {V : Fibre S I} {r : ℕ}
  {B : Base V} {G : B.Chart r κ} {O : G.Y.datum.Point → Prop} {pairs : FixedPair → Prop}

open BeyondBox.Height

/-- The empty list suffices for the diagonal. Positivity of the measured
classes will be proved separately on the cover. -/
def emptyList (R : Relative.Resolution pairs G) : Relative.System R.B Empty where
  cls := Empty.elim
  metric := Empty.elim
  good e := e.elim

variable (A : G.Lifts O) (R : Relative.Resolution pairs G)
  {u : Type*} [Fintype u] {f : G.Point → Option u → ℤ}

/-- The height of the common zero divisor is bounded by the height of P.
Only this one entry needs to be nonzero for the bound. -/
theorem common (Z : Relative.Zeros R.B f) (hp : ∀ z, f z none = B.readPrime z.b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Site A.Q,
      Sections.total (Z.metric.frame (G.specialize A z)) ≤ Real.log (S.N z.i) + C := by
  obtain ⟨C,hC,h⟩ := ((Z.comparison (G.specialize A)).divides none).upper
  refine ⟨C,hC,fun z => ?_⟩
  have he : f (G.specialize A z) none = S.N z.i := (hp _).trans (B.prime_eq z.i)
  have hv : 0 < S.N z.i := Nat.lt_trans Nat.one_pos (S.large z.i)
  have hz := h z
  simp only [Function.comp_apply,he,total_zero (Int.natCast_ne_zero.mpr hv.ne'),
    hInt,Int.natAbs_natCast,max_eq_right (Nat.one_le_cast.mpr hv)] at hz
  exact hz

variable (bound : Site A.Q → Prop) (σ t : ℝ)

def main (Z : Relative.Zeros R.B f) (z : G.Point) :=
  Sections.total (R.F.before z) + 2 * Metrics.total (Relative.base z) +
    (1 + r*t) * Sections.total (Z.metric.frame z)

/-- A comparison of heights for the pullback of the main class, together with
the order of the congruence ideal, supplies every field of Arithmetic. -/
theorem arithmetic (hr : 3 ≤ r) (Z : Relative.Zeros R.B f)
    (hp : ∀ z, f z none = B.readPrime z.b)
    (hb : ∀ z, bound z → HasSize (S.N z.i) 2 z.x z.c ∧ (S.N z.i:ℝ)^σ < z.p)
    {h : Sampling.Space A → ℝ}
    (hm : Dominated (Sampling.along A bound) h
      (fun w => main R t Z (G.specialize A (Sampling.view A w)))) :
    Nonempty (Arithmetic (FixedPair.dataOf pairs) κ (Sampling.along A bound)
      (fun w => S.N (Sampling.idx A w)) r B.D.E.P.slope σ t h) := by
  let U₀ := R.lift (emptyList R) A hr
  obtain ⟨C,_,hc⟩ := common A R Z hp
  obtain ⟨F,_,hf⟩ := U₀.diagonal hr 2
  obtain ⟨E,he⟩ := hm
  let M := max F (max C E)
  have h₁ : C ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : E ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hd := hf M (le_max_left _ _)
  refine ⟨G.Y.datum,⟨G.Y,R.allowed,rfl⟩,Sampling.point A,Sampling.general A bound,
    R.inverse.slope 2,one_pos.trans_le (R.inverse.one_le 2),M,?_⟩
  filter_upwards [Sampling.valid A bound,he,(Sampling.large A bound).eventually hd]
    with w hw hw' hi
  let z := Sampling.view A w
  obtain ⟨hs,hl⟩ := hb z hw
  obtain ⟨d,hk,hb'⟩ := hi z rfl hs
  refine ⟨z.p,z.c,hl,hs.2,⟨d,Sections.total (Z.metric.frame (G.specialize A z)),
    (hc z).trans (add_le_add le_rfl h₁),?_⟩⟩
  have he' : d.base = Metrics.total (B.D.E.P.base z.i z.c) := hb'.trans (total_poles _)
  rw [hk,he']
  exact hw'.trans (add_le_add le_rfl h₂)

end Arithmetic

section Conditions

open BeyondBox.BaseCase BeyondBox.Sparse BeyondBox.Height

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (W j)]
  {Λ : Finset (J → ℕ)} {θ : J → ℝ} {K N d r : ℕ} {δ σ : ℝ}
  {X : Inputs D W} {V : Fibre X.S (Σ j, D j)}
  {L : Layout ι W Λ} {B : Base V} {G : B.Chart r (L.Slots D)}
  {O : G.Y.datum.Point → Prop} {A : G.Lifts O}

variable {Q : LocalHeights.Chart V r (Layout.empty _ (L.Slots D))}

/-- The actual arithmetic tuples. In particular the free coefficient lift is
shared by every site. The test polynomial can vary between sites. -/
structure Accept (L : Layout ι W Λ) (X : Inputs D W) (K : ℕ) (σ : ℝ)
    {V : Fibre X.S (Σ j, D j)} {Q : LocalHeights.Chart V r (Layout.empty _ (L.Slots D))}
    (z : Site Q) : Prop where
  high : (X.S.N z.i:ℝ)^σ < z.p
  small : ∀ j, (z.c j).natAbs ≤ X.S.N z.i ^ 2
  recorded : ∃ c, ∀ j, (z.c j : ZMod (X.S.N z.i)) = L.record (X.a z.i) (X.start z.i) c j
  inside : ∀ j, Layout.unflatten D (z.x j) ∈ productGrid (X.g z.i)
  valid : ∀ j, L.Valid K (X.S.N z.i) z.c (Layout.unflatten D (z.x j))

omit [∀ j, Fintype (W j)]
theorem Accept.size {z : Site Q} (h : Accept L X K σ z) :
    HasSize (X.S.N z.i) 2 z.x z.c ∧ (X.S.N z.i:ℝ)^σ < z.p := by
  refine ⟨⟨?_,h.small⟩,h.high⟩
  intro i j
  have hx := Fintype.mem_piFinset.mp (h.inside i) j.1
  obtain ⟨hl,hu⟩ := (Widths.mem_grid _ _).mp hx j.2
  change 0 ≤ z.x i j at hl
  change z.x i j < ((X.g z.i j.1).side j.2:ℤ) at hu
  have := X.size z.i j.1 j.2
  omega

variable (A K σ)

/-- Restricting the generic filter to arithmetic tuples produces precisely
the open-set obligation needed by the existing sampling theorem. -/
theorem liftOpen {P : Sampling.Space A → Prop}
    (h : ∀ᶠ z in Sampling.along A (Accept L X K σ), P z) :
    ∃ W : Opens V (Fin r) (L.Slots D), ∀ᶠ i in U,
      ∀ p x q, Geometry.Admissible W (Layout.empty _ _) i p x q →
        (X.S.N i:ℝ)^σ < p →
        (∀ j, (q j).natAbs ≤ X.S.N i ^ 2) →
        (∃ c, ∀ j, (q j : ZMod (X.S.N i)) = L.record (X.a i) (X.start i) c j) →
        (∀ j, Layout.unflatten D (x j) ∈ productGrid (X.g i)) →
        (∀ j, L.Valid K (X.S.N i) q (Layout.unflatten D (x j))) →
        ∃ z, Sampling.idx A z = i ∧ P z := by
  obtain ⟨W,hW⟩ := Sampling.realize A _ h
  refine ⟨W,?_⟩
  filter_upwards [hW] with i hi p x q hx hp hq hc hg hv
  refine hi p x q hx ?_
  rintro z rfl rfl rfl rfl
  exact ⟨hp,hq,hc,hg,hv⟩

theorem avoid_bad (s : Finset ℕ) :
    ∀ᶠ z in Sampling.along A (Accept L X K σ), X.S.N (Sampling.idx A z) ∉ s := by
  have he := (Sampling.large A (Accept L X K σ)).eventually
    (X.S.eventually (s.sup id + 1))
  exact he.mono fun _ hz hn => (Nat.not_succ_le_self _) (hz.trans (le_sup (f := id) hn))

end Conditions

end BeyondBox.SupportModels
