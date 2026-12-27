module

public import BeyondBox.FieldParameters.Geometry
public import BeyondBox.FieldParameters.Formula

/-!
# One-prime precision and translated-lattice input for the canonical model
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open Filter BranchFactors BoxMoments.Geometry ArithmeticFunction
open scoped Moebius

namespace Canonical
variable {τ X ι : Type*} [Fintype ι] {R : Reduced τ} {m B b k d : ℕ} {T cost θ : ℝ}
    {pairs : Datum → Prop} {Z : Cover R ι m B} {hv : Truncated pairs}
    {M : Models pairs R} {hb : 0 < b} {hz : Z.bad ∣ b} {G : Region θ}
    {J : Coordinates τ} {F : Local X} {D : DepthRows F}

/-- The arithmetic part of the local precision lemma, evaluated on
ordinary integer points, one prime at a time. -/
structure Precision (Z : Cover R ι m B) (J : Coordinates τ)
    (E : Register (Vector τ) X) (T : ℝ) (b k d : ℕ) : Prop where
  modulus : E.Z.q = b * k ^ 3 * d ^ 2
  box : E.box = wholeBox R T
  digits : ∀ w, E.vector w = E.Z.read (coord J.u w) (coord J.v w)
  prim : E.H.primitive = E.Z.primitiveDigit
  exactAt : ∀ w ∈ signedBox R T, ∀ p : E.Z.U, p.val.val ∣ b*k →
    (E.H.exactAt p (E.vector w p) ↔ (R.F w.1).factorization p.val.val - 1 =
      k.factorization p.val.val)
  deep : ∀ w ∈ signedBox R T, ∀ p : E.Z.U, p.val.val ∣ d →
    (E.H.deep p (E.vector w p) ↔ 2 ≤ (R.F w.1).factorization p.val.val)
  charge : ∀ w ∈ signedBox R T, ∀ p : E.Z.U, p.val.val ∣ b*k →
    E.H.exactAt p (E.vector w p) → E.H.charge p (E.vector w p) =
    (p.val.val:ℝ) ^ (Z.branch.delta (Z.f w.1)).factorization p.val.val /
      (p.val.val:ℝ) ^ (Z.disc w.1).factorization p.val.val

theorem Precision.integral {E : Register (Vector τ) X}
    (P₀ : Precision Z J E T b k d)
    (hT : 1 ≤ T) (hk : 0 < k) (hc : 0 ≤ cost)
    (L₀ : (plane Z hv M hb hz J).Unrestricted G (wholeBox R T) T cost) :
    E.Integer (model Z hv M hb hz) G T cost k d where
  box := by
    intro w
    rw [P₀.box]
    exact primitive_box R T w
  scale := by
    intro w hw
    rw [P₀.box, whole_iff] at hw
    exact ⟨hw.1, (le_mul_of_one_le_right (by positivity : 0 ≤ (w.2.2:ℝ))
      (R.h_one _)).trans hw.2⟩
  prim := by
    intro w _ p
    rw [P₀.digits, P₀.prim]
    exact E.Z.primitiveDigit_iff (plane Z hv M hb hz J) p w
  exactAt := by
    intro w hw p hp
    change E.H.exactAt p (E.vector w p) ↔
      (repeats (R.F w.1)).factorization p.val.val = k.factorization p.val.val
    rw [repeats_factorization (R.nonzero _)]
    exact P₀.exactAt w hw p hp
  deep := by
    intro w hw p hp
    change E.H.deep p (E.vector w p) ↔ 1 ≤ (repeats (R.F w.1)).factorization p.val.val
    rw [P₀.deep w hw p hp, repeats_factorization (R.nonzero _)]
    omega
  charge := by
    intro w hw hl
    exact Modulus.amount_eq P₀.modulus (mul_pos hb hk) E.H (E.vector w)
      (Z.branch.delta (Z.f w.1)) (Z.disc w.1) (fun p hp ↦ P₀.charge w hw p hp (hl p hp))
  davenport := by
    intro z _
    rw [← P₀.box] at L₀
    exact Plane.davenport E hT hc L₀ P₀.digits k z

/-- Every analytic input concerns a single unrestricted class of a
translated lattice. All p-adic inputs are statements at one prime. -/
structure Inputs (Z : Cover R ι m B) (hv : Truncated pairs) (M : Models pairs R)
    (hb : 0 < b) (hz : Z.bad ∣ b) (G : Region θ) (D : DepthRows F) where
  coords : Coordinates τ
  table : ℝ → ℕ → ℕ → Register (Vector τ) X
  cost : ℝ
  nonneg : 0 ≤ cost
  unrestricted : ∀ᶠ T : ℝ in atTop,
    (plane Z hv M hb hz coords).Unrestricted G (wholeBox R T) T cost
  precision : ∀ᶠ T : ℝ in atTop, ∀ k ∈ cuts (L T), ∀ d ∈ cuts (L T), μ d ≠ 0 →
    Precision Z coords (table T k d) T b k d
  prime : ∀ᶠ T : ℝ in atTop, ∀ k ∈ cuts (L T), ∀ d ∈ cuts (L T), μ d ≠ 0 →
    ∀ᶠ n : ℕ in atTop, (table T k d).Prime (model Z hv M hb hz) D n k d

def Inputs.sieveData (I : Inputs Z hv M hb hz G D) : SieveData (model Z hv M hb hz) G D where
  table := I.table
  cost := I.cost
  nonneg := I.nonneg
  integer := by
    filter_upwards [eventually_ge_atTop 1, I.precision, I.unrestricted] with T ht hp hu
    intro k hk d hd he
    have h := hp k hk d hd he
    exact ⟨h.modulus, h.integral ht (mem_Icc.mp hk).1 I.nonneg hu⟩
  prime := I.prime

end Canonical

end BeyondBox.FieldParameters
