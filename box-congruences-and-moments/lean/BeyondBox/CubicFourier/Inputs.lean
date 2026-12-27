module

public import BeyondBox.CubicFourier.Physical
public import BeyondBox.CubicFourier.Projections

/-!
# Separating geometric inputs, weight variation and elementary box arithmetic
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open SquareAlgebra

variable {p : ℕ} [Fact p.Prime] {M L : ℝ} {m : ℕ} {S : Finset Lattice} {w : Lattice → ℂ}

def Short (L : ℝ) (t : Lattice) :=
  0 ≤ t.1 ∧ 0 ≤ t.2 ∧ (t.1 : ℝ) ≤ L ∧ (t.2 : ℝ) ≤ L

def PeriodWeights (S : Finset Lattice) (w : Lattice → ℂ) (L M : ℝ)
    (F : Site Lattice p) : Prop :=
  ∀ a, Short L a → ∀ b, Short L b → ∀ u, Short L u → ∀ v, Short L v → ∃ r s μ,
    Factors S (corr (corr w a b) u v) (fun x => red (F.atPoint x)) r s ∧ PeriodMass r s μ L M

def SquareWeights (S : Finset Lattice) (w : Lattice → ℂ) (L M : ℝ)
    (F : Site Lattice p) : Prop :=
  ∀ a, Short L a → ∀ b, Short L b → ∀ u, Short L u → ∀ v, Short L v →
    SmoothMass S (corr (corr w a b) u v) F.atPoint (L ^ 2) M

def RowModels (p : ℕ) [Fact p.Prime] (M : ℝ) : Prop :=
  ∀ b : Fin 4 → Plane p, Separated (b 0) (b 1) (b 2) (b 3) →
    ∃ E : Finset (ZMod p), (#E : ℝ) ≤ M ∧ ∀ x ∉ E, ∀ t : Finset (Fin 4), t.Nonempty →
      Nonempty (WeilModel t (rootRow b x) M)

def SurfaceModels (p : ℕ) [Fact p.Prime] (d : ℕ) : Prop :=
  ∀ (b : Quad (Plane (p ^ 2))) (c : ZMod (p ^ 2)), reduce p c ≠ 0 →
    Separated (red b.1.1) (red b.1.2) (red b.2.1) (red b.2.2) →
    Nonempty (Projections (rootPacket b c) d)

structure Ready {δ : ℝ} (W : Windows Lattice (Plane p) S w M (L ^ 2) δ)
    (F : Site Lattice p) : Prop where
  red_eq : ∀ t, red (F.map t) = W.π t
  left : ∀ t ∈ W.T, Short L t
  right : ∀ t ∈ W.U, Short L t

variable {F : Site Lattice p} {δ : ℝ}
    {W : Windows Lattice (Plane p) S w M (L ^ 2) δ}

theorem Ready.period (h : Ready W F) (hw : PeriodWeights S w L M F)
    (hr : RowModels p M) : ReducedInput W F M M where
  red_eq := h.red_eq
  mass a ha b hb u hu v hv :=
    hw a (h.left a ha) b (h.left b hb) u (h.right u hu) v (h.right v hv)
  curves := hr

theorem Ready.square {d : ℕ} (h : Ready W F) (hp : 5 ≤ p) (hw : SquareWeights S w L M F)
    (hg : SurfaceModels p d) : SquareInput W F M d where
  red_eq := h.red_eq
  mass a ha b hb u hu v hv :=
    hw a (h.left a ha) b (h.left b hb) u (h.right u hu) v (h.right v hv)
  geometry b c hc hs := (hg b c hc hs).map fun R => R.components hp

structure Fits (L M δ : ℝ) (m p b c T U : ℕ) : Prop where
  hL : 0 ≤ L
  hM : 0 ≤ M
  hd : 0 ≤ δ
  hb : 0 < b
  hc : 0 < c
  left : (m : ZMod p) * b ≠ 0
  right : (m : ZMod p) * c ≠ 0
  ht : T ≤ p
  hu : U ≤ p
  short : (b : ℝ) * T ≤ L
  short' : (c : ℝ) * U ≤ L
  first : 1 ≤ 64 * (T : ℝ) ^ 2 * δ ^ 2
  second : 1 ≤ 64 * (U : ℝ) ^ 2 * (δ ^ 2) ^ 2

structure Support (S : Finset Lattice) (w : Lattice → ℂ) (L M : ℝ) : Prop where
  size : (#S : ℝ) ≤ M * L ^ 2
  pad : Padded S w L

variable {b c T U : ℕ}

def Fits.windows (h : Fits L M δ m p b c T U) (hs : Support S w L M) :
    Windows Lattice (Plane p) S w M (L ^ 2) δ :=
  boxed h.hL h.hM h.hd hs.size hs.pad h.hb h.hc h.left h.right h.ht h.hu h.short h.short'
    h.first h.second

theorem Fits.ready (h : Fits L M δ m p b c T U) (hs : Support S w L M) (α β : ℤ) :
    Ready (h.windows hs) (affineSite p m α β) :=
  ⟨red_place p m,fun _ ht => box_small h.short ht,fun _ hu => box_small h.short' hu⟩

end BeyondBox.CubicFourier
