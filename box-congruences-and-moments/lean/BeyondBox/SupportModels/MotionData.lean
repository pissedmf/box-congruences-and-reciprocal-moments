module

public import BeyondBox.SupportModels.Projection
public import BeyondBox.SupportModels.Marking

/-!
# Mapping the constrained family to all observed sites
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

section Images

namespace Curve

open Systems MapSpaces Dimension Poles Deformations

variable {I : Type*} {Z ι J : Type*} [Fintype Z] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N r e : ℕ} {S : Source}
  {b : ι → J} {θ μ : J → ℝ} {n : J → ℕ}
  {U : Original S Z I r} {D : S.α →₀ ℕ}
  {P : Selection U (Original.exponent S e)} {M : Universal P}

namespace Observed

variable (A : Observed U Λ)

structure Evaluation (A : Observed U Λ) (D : S.α →₀ ℕ) (K N e : ℕ)
    (b : ι → J) (θ μ : J → ℝ) (n : J → ℕ) where
  B : ∀ j, Marking.Block (A.site D K N e j) b θ μ n (indices (U := U) e j)
  formula : ∀ j x, (∀ i, U.C.bounded (Original.exponent S e • U.H j i) (x i)) →
    (A.site D K N e j).sections ((A.site D K N e j).initial +
      (B j).project (packAt (U := U) e j x - anchor (U := U) e j)) =
        A.read (fun z => U.z z ^ Original.exponent S e) x

variable {A} (B : M.Pull D)

def Divides (A : Observed U Λ) :=
  ∀ y j l p, B.E y p ≤ zeros U.C (Cluster.value (M.z y ∘ A.a) l
    (A.read (M.z y) (M.x y j))) p

theorem coefficients (A : Observed U Λ) (K N : ℕ) (y : M.A.Point)
    (hy : B.cut.Meets y) (j : Fin r) : (A.site D K N e j).c = M.z y ∘ A.a := by
  funext l
  exact ((Paths.base A.h D K N).after e (A.V.z (A.a l))).trans (by
    rw [A.param]
    exact (B.shared y hy (A.a l)).symm)

theorem image (E : A.Evaluation D K N e b θ μ n) (h : Divides B A)
    (y : M.A.Point) (hy : B.cut.Meets y) (j) :
    packAt (U := U) e j (M.x y j) ∈ (E.B j).inside (anchor (U := U) e j) := by
  intro i l
  let T := A.site D K N e j
  change (A.V.C.place (marks D i)).atLeast (Original.exponent S e * D (marks D i))
    (Cluster.value T.c l (T.sections (T.initial +
      (E.B j).project (packAt (U := U) e j (M.x y j) - anchor (U := U) e j))))
  have hz : (fun z => U.z z ^ Original.exponent S e) = M.z y :=
    (funext (B.shared y hy)).symm
  dsimp only [T]
  rw [A.curve,coefficients B A K N y hy,E.formula j _ (B.bounded y hy j),hz]
  exact B.vanishes (Original.positive S e) y hy _ (h y j l) i

end Observed

end Curve

end Images

section Assemble

namespace Curve

open Systems MapSpaces Dimension Poles Deformations

variable {I : Type*} {Z ι J : Type*} [Fintype Z] [Fintype I] [Fintype ι] [Fintype J]
  {Λ : Finset (ι → ℕ)} {K N r e : ℕ} {S : Source}
  {b : ι → J} {θ μ : J → ℝ} {n : J → ℕ}
  {U : Original S Z I r} {D : S.α →₀ ℕ}
  {A : Observed U Λ} (T : AffineChart A b)

namespace AffineChart

/-- Input from ordinary evaluation at marks. Each block is represented
in a basis of its kernel. The linear forms use the output bases. -/
structure MarkedFrame (T : AffineChart A b) (D : S.α →₀ ℕ)
    (K N e : ℕ) (θ μ : J → ℝ) (n : J → ℕ) (j : Fin r)
    (amount : Fin (A.site D K N e j).s → ℕ) where
  split : Modification.Split (A.site D K N e j) b n θ μ amount
  embed : ∀ i, (Fin (split.dim i) → S.k) →ₗ[S.k]
    (Observed.indices (U := U) e j → S.k)
  support : ∀ i z u, T.group u ≠ i → ∀ l, embed i z ⟨u,l⟩ = 0
  mark : (Observed.indices (U := U) e j → S.k) →ₗ[S.k] (Marking.Marks n μ → S.k)
  basis : ∀ x, mark x = 0 → ∃ z : ∀ i, Fin (split.dim i) → S.k, (∑ i, embed i (z i)) = x
  form : ∀ i z l, T.atSite D K N e j (embed (b i) z) ⟨i,l⟩ = split.form i z l

namespace MarkedFrame

variable {T} {j : Fin r} (W : T.MarkedFrame D K N e θ μ n j
    ((A.site D K N e j).data.residual N))

def combine : W.split.marked.Digits →ₗ[S.k] (Observed.indices (U := U) e j → S.k) where
  toFun z := ∑ i, W.embed i (z i)
  map_add' x y := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => map_add (W.embed i) (x i) (y i)
  map_smul' t x := by
    rw [Finset.smul_sum]
    exact sum_congr rfl fun i _ => map_smul (W.embed i) t (x i)

theorem restrict (z) : T.atSite D K N e j (W.combine z) = W.split.marked.project z := by
  funext ⟨i,l⟩
  change T.atSite D K N e j (∑ v, W.embed v (z v)) ⟨i,l⟩ = W.split.form i (z (b i)) l
  rw [map_sum,Finset.sum_apply,sum_eq_single_of_mem (b i) (mem_univ _)]
  · exact W.form i _ l
  exact fun k _ hk => T.other e j (W.embed k (z k)) (W.support k (z k)) i hk l

def block : Marking.Block (A.site D K N e j) b θ μ n (Observed.indices (U := U) e j) where
  split := W.split
  embed := W.combine
  mark := W.mark
  project := T.atSite D K N e j
  basis := W.basis
  restrict := W.restrict

end MarkedFrame

def evaluation (W : ∀ j, T.MarkedFrame D K N e θ μ n j
    ((A.site D K N e j).data.residual N)) :
    A.Evaluation D K N e b θ μ n where
  B j := (W j).block
  formula := T.formula D K N e

end AffineChart

end Curve

end Assemble

end BeyondBox.SupportModels
