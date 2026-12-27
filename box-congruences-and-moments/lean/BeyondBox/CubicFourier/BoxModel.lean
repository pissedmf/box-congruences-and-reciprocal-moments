module

public import BeyondBox.CubicFourier.Fits
public import BeyondBox.CubicFourier.Samples

/-!
# Constructing all the differencing windows and the congruence model
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open SquareSieve

variable {p q r m : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {H M l c κ : ℝ} {S : Samples} {W : Weight} {a : Triple} {d : ℕ} {hard : Bool}

structure PrimeData (H : ℝ) (m p q r : ℕ) : Prop where
  first : Grid.InBand H p
  second : Grid.InBand H q
  third : Grid.InBand H r
  size₁ : (p : ℝ) ≤ 2 * H ^ (7 / 16 : ℝ)
  size₂ : (q : ℝ) ≤ 2 * H ^ (3 / 8 : ℝ)
  pq : p.Coprime q
  pr : p.Coprime r
  qr : q.Coprime r
  pm : p.Coprime m
  qm : q.Coprime m
  rm : r.Coprime m

structure BoxModel (R : Rectangle W H m a) (p q r : ℕ)
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] (hard : Bool) (M c : ℝ) (d : ℕ) where
  size : Support R.D R.w (H / m) M
  weights₁ : PeriodWeights R.D R.w (H/m) M (affineSite p m a.1 a.2.1)
  weights₂ : PeriodWeights R.D R.w (H/m) M (affineSite q m a.1 a.2.1)
  weights₃ : PeriodWeights R.D R.w (H/m) M (affineSite r m a.1 a.2.1)
  complete : hard = true → SquareWeights R.D R.w (H/m) M (affineSite r m a.1 a.2.1)
  curves₁ : RowModels p M
  curves₂ : RowModels q M
  curves₃ : RowModels r M
  surface : hard = true → SurfaceModels r d
  line : PoissonLine ((p*q*r)^2) H m (p*q*r : ℕ) M
  mass : ∀ z, line.mass z =
      ((m : ℂ) * (((p*q*r : ℕ) : ℝ) : ℂ) ^ 2 / H ^ 3) *
      ∑ y ∈ R.Y with ((y : ℤ) : ZMod ((p*q*r)^2)) = z, R.g y
  riemann : ‖line.main * (R.grid p q r).plain (H / m) - c‖ ≤ M / (H / m)

namespace BoxModel

variable {R : Rectangle W H m a}

def ordinary (B : BoxModel R p q r hard M c d) (h : Regime H M l m)
    (P : PrimeData H m p q r) : Grid.Ordinary (R.grid p q r) H m M := by
  have h₁ : ((1 : ℕ) : ℝ) ≤ 2 * H ^ (3 / 4 : ℝ) := by
    have := Real.one_le_rpow h.one (by norm_num : (0 : ℝ) ≤ 3 / 4)
    push_cast
    linarith
  let F := h.ordinary P.first P.pm (Nat.coprime_one_right p) (Nat.coprime_one_right p)
    one_pos one_pos h₁ h₁
  let G := h.ordinary P.second P.qm P.pq.symm (Nat.coprime_one_right q) (Fact.out : p.Prime).pos
    one_pos P.first.2.2 h₁
  let T := h.ordinary P.third P.rm P.pr.symm P.qr.symm (Fact.out : p.Prime).pos
    (Fact.out : q.Prime).pos P.first.2.2 P.second.2.2
  have e (n : ℕ) (t : Lattice) (ht : t ∈ box n (shortLength H)) :
      red ((affineSite n m a.1 a.2.1).map t) = 0 :=
    (red_place n m t).trans (place_period m n _ t ht)
  exact ⟨F.windows B.size,G.windows B.size,T.windows B.size,e p,e p,e q,
    (F.ready B.size a.1 a.2.1).period B.weights₁ B.curves₁,
    (G.ready B.size a.1 a.2.1).period B.weights₂ B.curves₂,
    (T.ready B.size a.1 a.2.1).period B.weights₃ B.curves₃⟩

def square (B : BoxModel R p q r hard M c d) (h : Regime H M l m)
    (P : PrimeData H m p q r) (hh : hard = true) : Grid.Hard (R.grid p q r) H m l M d := by
  let F := h.square P.first P.second P.third P.size₁ P.size₂ P.rm P.pr.symm P.qr.symm
  exact ⟨F.windows B.size,place_period m (p^2) (longLength H m p),
    place_period m (q^2) (longLength H m q),
    (F.ready B.size a.1 a.2.1).square P.third.1 (B.complete hh) (B.surface hh)⟩

def model (B : BoxModel R p q r hard M c d) (h : Regime H M l m) (P : PrimeData H m p q r)
    (hs : Matches S W H (p*q*r)) :
    Model hard Lattice p q r H (p*q*r : ℕ) m κ l c M
      (row S W H (p*q*r) m (residue m a)) d :=
  R.model h.pos P.pq (Nat.coprime_mul_iff_left.mpr ⟨P.pr,P.qr⟩) hs
    (B.ordinary h P) (B.square h P) B.line B.riemann B.mass

end BoxModel

end BeyondBox.CubicFourier
