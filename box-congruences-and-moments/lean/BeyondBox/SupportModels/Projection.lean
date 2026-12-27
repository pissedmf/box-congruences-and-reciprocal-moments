module

public import BeyondBox.SupportModels.Observation

/-!
# The matrix projector in complete section spaces
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

section Project

namespace Curve

open Systems MapSpaces Dimension Poles Deformations

section Algebra

variable {I E k F α : Type*} [Field k] [Field F] [Algebra k F]
  [AddCommGroup E] [Module k E]
  {C : Poles.Curve k F α} {H : I → α →₀ ℕ}

theorem product {D B : α →₀ ℕ} {x y : F}
    (hx : C.bounded D x) (hy : C.bounded B y) : C.bounded (D+B) (x*y) := by
  apply (bound_iff ..).mpr
  intro p
  rw [_root_.add_apply,Nat.cast_add,neg_add,WithTop.coe_add,(C.place p).v.map_mul]
  exact add_le_add ((bound_iff ..).mp hx p) ((bound_iff ..).mp hy p)

variable (W : MapSpaces.Frame C H) (f : E →ₗ[k] (I → F))
  (h : ∀ x i, C.bounded (H i) (f x i))

def elevate : E →ₗ[k] (Variables W.n → k) :=
  LinearMap.pi fun i => (LinearMap.proj i.2).comp
    ((W.basis i.1).equivFun.toLinearMap.comp
      (((LinearMap.proj i.1).comp f).codRestrict (sections C (H i.1)) (fun x => h x i.1)))

theorem reconstruct (x : E) : values W.b (elevate W f h x) = f x := by
  funext i
  let s : sections C (H i) := ⟨f x i,h x i⟩
  change value W.b (unpack (elevate W f h x)) i = _
  rw [← W.recombine,W.coord_apply]
  change ((W.basis i).equivFun.symm ((W.basis i).equivFun s)).val = _
  rw [LinearEquiv.symm_apply_apply]

end Algebra

variable {I : Type*} {Z ι J : Type*} [Fintype Z] [Fintype I] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N r e : ℕ} {S : Source}
  {b : ι → J} {θ μ : J → ℝ} {n : J → ℕ}
  {U : Original S Z I r} {D : S.α →₀ ℕ}
  {A : Observed U Λ} (T : AffineChart A b)

namespace AffineChart

variable (e : ℕ) (j : Fin r)

abbrev source := U.lifted (Original.exponent S e) j

abbrev target := A.V.lifted (Original.exponent S e) j

def evaluate :=
  (T.R.mul (fun i => U.z i ^ Original.exponent S e) S.k).comp
    (values (source (U := U) e j).b)

omit [Fintype Z] in
theorem bounded (x) (i) :
    A.V.C.bounded (Original.exponent S e • A.V.H j i) (T.evaluate e j x i) := by
  rw [A.curve]
  let E := Original.exponent S e
  let W := source (U := U) e j
  let f := value W.b (unpack x)
  let g := fun l => T.R.entry (fun z => U.z z ^ E) i l
  let M := sections U.C (E • A.V.H j i)
  change (∑ l, f l * g l) ∈ M
  refine M.sum_mem fun l _ => ?_
  dsimp only [g,Reading.entry]
  cases he : T.R.column i l with
  | none => simp
  | some z =>
    have h := product (W.bounded (unpack x) l) (U.powers (U.base z) (Original.positive S e))
    refine larger ?_ h
    intro p
    have hu := T.poles j i l z he p
    simpa only [E,_root_.add_apply,_root_.smul_apply,smul_eq_mul,mul_add] using
      Nat.mul_le_mul_left (Original.exponent S e) hu

def project := elevate (target (A := A) e j) (T.evaluate e j) (T.bounded e j)

omit [Fintype Z] in
theorem output (x) : values (target (A := A) e j).b (T.project e j x) =
    T.R.matrix (fun z => U.z z ^ Original.exponent S e)
      (values (source (U := U) e j).b x) :=
  reconstruct _ _ _ _

end AffineChart

end Curve

end Project

section Evaluate

namespace Curve

open Systems MapSpaces Dimension Poles Deformations

variable {I : Type*} {Z ι J : Type*} [Fintype Z] [Fintype I] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N r e : ℕ} {S : Source}
  {b : ι → J} {θ μ : J → ℝ} {n : J → ℕ}
  {U : Original S Z I r} {D : S.α →₀ ℕ}
  {A : Observed U Λ} (T : AffineChart A b)

namespace AffineChart

variable (D : S.α →₀ ℕ) (K N e : ℕ) (j : Fin r)

def atSite : (Observed.indices (U := U) e j → S.k) →ₗ[S.k]
    (Variables (A.site D K N e j).n → S.k) := T.project e j

theorem formula (x : I → S.F) (hx : ∀ i, U.C.bounded (Original.exponent S e • U.H j i) (x i)) :
    (A.site D K N e j).sections ((A.site D K N e j).initial +
      T.atSite D K N e j (Observed.packAt (U := U) e j x - Observed.anchor (U := U) e j)) =
        A.read (fun z => U.z z ^ Original.exponent S e) x := by
  let Y := source (U := U) e j
  let W := target (A := A) e j
  let q := Original.exponent S e
  let f := fun z => U.z z ^ q
  let y := fun i => U.x j i ^ q
  have h₁ : values W.b (Observed.anchor (U := A.V) e j) = fun i => A.V.x j i ^ q :=
    funext (A.V.powered (Original.positive S e) j)
  have h₂ : values Y.b (Observed.anchor (U := U) e j) = y :=
    funext (U.powered (Original.positive S e) j)
  have h₃ : values Y.b (Observed.packAt (U := U) e j x) = x :=
    funext (Y.value_eq hx)
  have h₄ : (fun i => A.V.x j i ^ q) = T.R.apply f y := by
    rw [A.initial,T.read]
    have he := T.R.maps U.z (U.x j) (iterateFrobenius S.F S.p (S.b*e))
    simpa only [Function.comp_def,iterateFrobenius_def,Original.exponent,q,f,y] using he
  change values W.b (Observed.anchor (U := A.V) e j +
      T.project e j (Observed.packAt (U := U) e j x - Observed.anchor (U := U) e j)) = _
  rw [map_add,h₁,h₄]
  have h₅ (a) : values W.b (T.project e j a) = T.R.matrix f (values Y.b a) :=
    T.output e j a
  rw [h₅,map_sub,h₃,h₂,T.read]
  exact T.R.affine f x y

omit [Fintype Z] in
theorem other {k : J} (x : Observed.indices (U := U) e j → S.k)
    (hs : ∀ u, T.group u ≠ k → ∀ l, x ⟨u,l⟩ = 0)
    (i : ι) (hi : k ≠ b i) (l) :
    T.project e j x ⟨i,l⟩ = 0 := by
  let W := target (A := A) e j
  have hz : values W.b (T.project e j x) i = 0 := by
    rw [show values W.b (T.project e j x) = _ from T.output e j x]
    refine sum_eq_zero fun u _ => ?_
    by_cases hu : T.group u = k
    · simp [Reading.entry,T.blocks i u (by rw [hu]; exact hi)]
    refine mul_eq_zero_of_left ?_ _
    change value (source (U := U) e j).b (unpack x) u = 0
    refine sum_eq_zero fun l _ => mul_eq_zero_of_left ?_ _
    exact (congrArg (algebraMap S.k S.F) (hs u hu l)).trans (map_zero _)
  exact congrFun (W.independent (unpack (T.project e j x)) i hz) l

end AffineChart

end Curve

end Evaluate

end BeyondBox.SupportModels
