module

public import BeyondBox.StructuredEnergy.Geometry
public import Mathlib.Analysis.Real.Sqrt

/-!
# Counting all nonlinear plane curves from path-free curves
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

open scoped Polynomial.Bivariate

open BeyondBox.ExpansionReduction

variable {K : Type*} [Field K] [DecidableEq K] {d : ℕ} {A B : Finset K}
  {R J : ℝ} {P Q : K[X]}

/-- Solve the quadratic inequality without losing an extra factor of n. -/
private theorem solve_square {x u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : x^2 ≤ u*x + v^2) : x ≤ u+v := by
  by_contra! h'
  nlinarith [mul_pos (show 0 < x-u-v by linarith) (show 0 < x+v by linarith)]

private theorem oriented_bound {ι : Type*} {S : Finset ι} {x y : ι → K}
    (hinj : ∀ a b, x a = x b → y a = y b → a = b)
    (hx : ∀ a ∈ S, x a ∈ A) (hy : ∀ a ∈ S, y a ∈ B)
    (proj : SmoothProjection K) (hp : 0 < P.natDegree) (hk : P.natDegree ≤ Q.natDegree)
    (hd : Q.natDegree ≤ d) (hc : (Q.natDegree : K) ≠ 0)
    (hn : ∀ a b, P ≠ C a * Q + C b)
    (hparam : ∀ a ∈ S, ∃ u, P.eval u = x a ∧ Q.eval u = y a)
    (pc : GeometricBound A A (d^2) R) (hR : 0 ≤ R)
    (hb : ((B-B).card : ℝ) ≤ J) :
    (S.card : ℝ) ≤ (d:ℝ)^3 + d * Real.sqrt (J * R) := by
  let u := fun a => if h : a ∈ S then (hparam a h).choose else 0
  have hu : ∀ a ∈ S, P.eval (u a) = x a ∧ Q.eval (u a) = y a := by
    intro a ha
    simpa only [u,dite_eq_left ha] using (hparam a ha).choose_spec
  have hi : Set.InjOn u (↑S : Set ι) := by
    intro a ha b hbb he
    exact hinj a b ((hu a ha).1.symm.trans ((congrArg (fun w => P.eval w) he).trans
      (hu b hbb).1)) ((hu a ha).2.symm.trans ((congrArg (fun w => Q.eval w) he).trans
      (hu b hbb).2))
  have hpx : ∀ a ∈ S.image u, P.eval a ∈ A := by
    intro a ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    rw [(hu w hw).1]
    exact hx w hw
  have hqy : ∀ a ∈ S.image u, Q.eval a ∈ B := by
    intro a ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    rw [(hu w hw).2]
    exact hy w hw
  have h := parameter_count hp hk hd (crit_differences hd) hR hqy
    (fun _ ht => good_image proj hp hk hd hc hn hpx pc ht)
  rw [card_image_of_injOn hi] at h
  have hj : 0 ≤ J := le_trans (by positivity) hb
  apply solve_square (by positivity) (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  apply h.trans
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq (by ring))

/-- The nonlinear estimate with exact degree and difference-set factors. -/
theorem nonlinear_bound (norm : PlaneLuroth K) (proj : SmoothProjection K)
    (hc : ∀ m : ℕ, 0 < m → m ≤ 2*d → (m:K) ≠ 0)
    (ha : ((A-A).card : ℝ) ≤ J) (hb : ((B-B).card : ℝ) ≤ J) (hR : 0 ≤ R)
    (paa : GeometricBound A A ((2*d)^2) R) (pbb : GeometricBound B B ((2*d)^2) R)
    (pab : GeometricBound A B d R) {F : K[X][Y]}
    (hi : Irreducible F) (hn : Nonlinear F) (hd : BoxDeg F d) :
    ((planeSites A B F).card : ℝ) ≤
      R + ((2*d:ℕ) : ℝ)^3 + (2*d:ℕ) * Real.sqrt (J*R) := by
  by_cases hf : PathFree F
  · exact (pab _ hi hf hd).trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  obtain ⟨P,Q,hp,hk,hq,hdep,hxy⟩ := norm F d hi hn hd hf
  have hch := hc _ (hp.trans_le hk) hq
  have hx : ∀ w ∈ planeSites A B F, w.1 ∈ A :=
    fun _ hw => (mem_product.mp (mem_filter.mp hw).1).1
  have hy : ∀ w ∈ planeSites A B F, w.2 ∈ B :=
    fun _ hw => (mem_product.mp (mem_filter.mp hw).1).2
  apply le_trans _ (add_le_add (le_add_of_nonneg_left hR) le_rfl)
  rcases hxy with hs|hs
  · exact oriented_bound (x := Prod.fst) (y := Prod.snd) (fun _ _ => Prod.ext)
      hx hy proj hp hk hq hch hdep (fun _ hw => hs _ _ (mem_filter.mp hw).2) paa hR hb
  · exact oriented_bound (x := Prod.snd) (y := Prod.fst) (fun _ _ h₂ h₁ => Prod.ext h₁ h₂)
      hy hx proj hp hk hq hch hdep (fun _ hw => hs _ _ (mem_filter.mp hw).2) pbb hR ha

end BeyondBox.StructuredEnergy
