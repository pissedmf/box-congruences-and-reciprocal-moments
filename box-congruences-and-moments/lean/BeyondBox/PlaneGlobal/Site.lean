module

public import BeyondBox.PlaneGlobal.Extension
public import BeyondBox.PlaneGlobal.Motion

/-!
# The original local Laurent data on the chosen horizontal branch
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Scaling BeyondBox.PlaneDeformation BeyondBox.FibreFamily
open scoped Classical

namespace BeyondBox.PlaneGlobal

open CurveValuation.Geometric

variable {k : Type} [Field k] {γ : Fin 2 → ℝ} {δ ζ : ℝ} {d E L : ℕ}
  {T : Frozen k (Fin 2) γ δ} {W : Weights T} {U : PlaneGlobal.Original T d E L ζ}
  {c : T.C}

structure Site (W : Weights T) (U : PlaneGlobal.Original T d E L ζ) (c : T.C) where
  B : Model k (Slot (T.m c)) d W.q
  equations : ∀ P ∈ (U.data c).equations (T.l c) (T.m c),
    MvPolynomial.aeval (B.raw (W.weight c)) P = 0
  constant : ∀ a, Constant B.D B.A (algebraMap k B.K a)

namespace Site

variable (J : Site W U c)

def data : Laurent.Data (W.root c J.B) γ d (T.b c) k where
  l := T.l c
  freeze := U.frozen c
  short := T.start c
  embed := algebraMap k J.B.K
  constant := J.constant
  polynomial := (U.data c).polynomial
  total := (U.data c).total
  point := (U.data c).base
  motion := W.motion c J.B
  starts := W.starts c J.B (U.data c) J.equations

theorem gradient : J.data.gradient :=
  (U.data c).initial_gradient (algebraMap k J.B.K)

theorem tests (κ : Fin 2 → ℕ) (hp : 0 < κ 0 + κ 1) (hκ : ∀ i, κ i ≤ E) :
    ∃ p ∈ flags d κ, J.data.passes (flag p) :=
  (U.data c).initial_tests (algebraMap k J.B.K) κ hp hκ

theorem contact : J.data.contact := by
  have h := ((U.data c).systems (algebraMap k J.B.K) (J.B.raw (W.weight c))).mp
    (fun P hp => J.equations P (Or.inl hp))
  have he := funext (W.expanded c J.B)
  rw [← he] at h
  let x := fun j => J.data.base j +
    PowerSeries.X^(T.b c) * ((J.data.motion j).initial : PowerSeries J.B.K)
  have hv := (Laurent.contact_iff (b := T.b c) (n := T.m c)
    (algebraMap k J.B.K) (U.data c).total x).mp h
  rw [show Laurent.divided (T.b c) x = J.data.original + J.data.displacement from
    J.data.moved] at hv
  exact hv

abbrev F := J.data.formal J.gradient J.contact

theorem same : J.F.raw.contact.table = J.B.x := by
  funext i
  apply Subtype.ext
  exact W.block_at c J.B i.1 i.2

theorem base : J.F.embed.toAlgebra = J.B.coeff := toAlgebra_algebraMap

theorem residue : J.F.constants.reduce.toAlgebra = J.B.residue := by
  change J.B.constants.reduce.toAlgebra = _
  rw [J.B.compatible,toAlgebra_algebraMap]

theorem dense : J.F.dense := by
  unfold Formal.dense
  rw [J.base,J.same]
  exact J.B.density

def profile : J.F.profile := by
  unfold Formal.profile
  rw [J.base,J.residue]
  unfold Contact.dimension
  rw [J.same]
  have he : Fintype.card (Slot (T.m c)) = 4*T.m c+2 := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    ring
  rw [← he]
  exact J.B.profile

theorem image_dimension :
    J.F.imageDimension = coordinateRank k (fun a : Low W c => J.B.red a.val) := by
  unfold Formal.imageDimension
  rw [J.residue]
  unfold Contact.projected
  rw [J.same]
  rfl

end Site

end BeyondBox.PlaneGlobal
