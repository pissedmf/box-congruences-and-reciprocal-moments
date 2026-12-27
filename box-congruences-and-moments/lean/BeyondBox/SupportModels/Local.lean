module

public import BeyondBox.SupportModels.Base

/-!
# Projective widths and local quotient matrices
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

section Outputs

open BeyondBox.BaseCase BeyondBox.Sparse

namespace Local

variable {J ι : Type*} [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  {Λ : Finset (J → ℕ)} {p r : ℕ} [Fact p.Prime]
  (L : Layout ι W Λ)

def index : ι ≃ Σ j, W j :=
  Equiv.ofBijective (fun i => ⟨L.b i,L.row i⟩) L.all

/-- Unstack the measured rows and remove the shared affine offsets. -/
def linear (q : L.Slots D → ℤ) (j : J) (x : D j → ℤ) (w : W j) : ℤ :=
  let i := (index L).symm ⟨j,w⟩
  L.matrix q (Pi.single j x) i - L.matrix q 0 i

theorem reduce {a : Maps D W p} {s : Values W p}
    {q : L.Slots D → ℤ} {c : Systems.Entries L.Γ → ZMod p}
    (h : ∀ k, (q k : ZMod p) = L.record a s c k)
    (j : J) (x : D j → ℤ) (w : W j) :
    (linear L q j x w : ZMod p) = a j x w := by
  let f (v : Σ j, W j) := a v.1 ((Pi.single j x : Digits D) v.1) v.2
  have he := congrArg f ((index L).apply_symm_apply ⟨j,w⟩)
  change f _ = a j ((Pi.single j x : Digits D) j) w at he
  rw [Pi.single_eq_same] at he
  dsimp only [linear]
  rw [Int.cast_sub,L.lifted a s h,L.lifted a s h]
  simp only [Layout.read,observe,Pi.add_apply,Pi.zero_apply,map_zero,zero_add,add_sub_cancel_right]
  exact he

def width (x : Fin r → Layout.Vector D) (j : J) : Widths (D j) where
  side d := max 1 (univ.sup fun i => (x i ⟨j,d⟩).natAbs)
  pos _ := lt_of_lt_of_le one_pos (le_max_left _ _)

variable [Fintype J]

theorem width_le {g : ∀ j, Widths (D j)} {x : Fin r → Layout.Vector D}
    (hx : ∀ i, Layout.unflatten D (x i) ∈ productGrid g) (j : J) (d : D j) :
    (width x j).side d ≤ (g j).side d := by
  refine max_le ((g j).pos d) (Finset.sup_le_iff.mpr fun i _ => ?_)
  obtain ⟨hl,hu⟩ := (Widths.mem_grid _ _).mp (Fintype.mem_piFinset.mp (hx i) j) d
  change 0 ≤ x i ⟨j,d⟩ at hl
  change x i ⟨j,d⟩ < ((g j).side d:ℤ) at hu
  omega

end Local

end Outputs

section Places

open IsLocalRing Matrix

namespace Local

variable {D W : Type*} [Fintype D] [Fintype W] {p : ℕ} [Fact p.Prime]
  {h : Widths D} {U : Submodule ℝ (Space D)} {t s : ℝ}
  {y : (D → ℤ) → W → ℤ}

/-- A frame in the saturated lattice. The root law is expressed before any
identification of the norm s of the corrected divisor with a prime power. -/
structure Place (h : Widths D) (U : Submodule ℝ (Space D)) (y : (D → ℤ) → W → ℤ)
    (p : ℕ) (t s : ℝ) where
  O : Type
  [ring : CommRing O]
  [localRing : IsLocalRing O]
  f : ZMod p →+* ResidueField O
  k : ℕ
  M : Matrix (Fin k) (Fin k) O
  A : Matrix W (Fin k) O
  d : ℕ
  B : Module.Basis (Fin d) ℤ (h.lattice U)
  pure : Fin d ↪ Fin k
  quotient : ∀ i j, A i (pure j) = (y (h.digits U (B j)) i : O)
  π : O
  kernel : ∀ i j, π ∣ (A*M) i j
  norm : O →*₀ ℝ
  nonneg : ∀ x, 0 ≤ norm x
  integral : ∀ x, norm x ≤ 1
  root : ∃ a b : ℕ, 0 < b ∧ (b:ℝ)*t = a ∧ norm π ^ b = s ^ a
  nz : 0 < norm M.det

attribute [instance] Place.ring Place.localRing

variable (P : Place h U y p t s) {a : (D → ℤ) →+ (W → ZMod p)}

omit [Fintype D] [Fintype W] [Fact p.Prime] in
theorem Place.size (hs : s = (p:ℝ)⁻¹) : P.norm P.π = (p:ℝ)^(-t) := by
  obtain ⟨m,n,hn,ht,h⟩ := P.root
  have he : (P.norm P.π)^n = ((p:ℝ)^(-t))^n := by
    rw [h,hs,← Real.rpow_mul_natCast (Nat.cast_nonneg p),neg_mul,mul_comm t,ht,
      Real.rpow_neg (Nat.cast_nonneg p),Real.rpow_natCast,inv_pow]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact (pow_lt_pow_left₀ hl (P.nonneg _) hn.ne').ne he
  exact (pow_lt_pow_left₀ hl (by positivity) hn.ne').ne he.symm

omit [Fintype D] [Fintype W] in
theorem Place.lifts (hy : ∀ x i, (y x i : ZMod p) = a x i) :
    Joint.Lifts (h.direction U a) P.A P.f := by
  rintro _ ⟨u,rfl⟩
  let c := P.B.repr u
  let x : Fin P.k → P.O := ∑ j, (c j:P.O) • (Pi.single (P.pure j) 1 : Fin P.k → P.O)
  have he : a (h.digits U u) = ∑ j, c j • a (h.digits U (P.B j)) := by
    calc
      _ = a (h.digits U (∑ j, c j • P.B j)) :=
        congrArg (fun v => a (h.digits U v)) (P.B.sum_repr u).symm
      _ = _ := by simp only [map_sum,map_zsmul]
  refine ⟨x,fun i => ?_⟩
  change IsLocalRing.residue _ ((P.A *ᵥ x) i) = P.f (a (h.digits U u) i)
  rw [he]
  simp only [x,mulVec_sum,mulVec_smul,mulVec_single_one,Finset.sum_apply,map_sum,
    Pi.smul_apply,Matrix.col,Matrix.transpose_apply,P.quotient]
  simp only [smul_eq_mul,zsmul_eq_mul,← hy,map_mul,map_intCast]

def Place.finite (hy : ∀ x i, (y x i : ZMod p) = a x i) (hs : s = (p:ℝ)⁻¹) :
    Joint.AtPrime (h.direction U a) t where
  O := P.O
  f := P.f
  k := P.k
  M := P.M
  A := P.A
  lifts := P.lifts hy
  π := P.π
  contact := P.kernel
  norm := P.norm
  integral := P.integral
  size := P.size hs
  nz := P.nz

end Local

end Places

end BeyondBox.SupportModels
