module

public import BeyondBox.NewPoints.Grid
public import BoxMoments.Birational.Projective
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import BoxMoments.Birational.Generators

/-!
# The transverse grid and the exceptional height
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BeyondBox.NewDiscriminant

section

open Finset Filter BoxMoments

variable {P : Type} {s N : ℕ} {X : ℕ → ℝ} {A : ℕ → Finset P} {lam μ : ℝ}

/-- Affine inputs at the successive parameters, including the integral
representatives of the projective dual variable. -/
structure Input (P : Type) (s N : ℕ) where
  k : ℕ
  site : Fin s → P
  w : Fin (N + 1) → ℕ

def dualHeight (w : Fin (N+1) → ℕ) := Metrics.projective fun j => (w j : ℤ)

theorem dualHeight_le {D p : ℕ} (hp : p.Prime) (w : Fin (N+1) → ℕ)
    (hw : ∀ j, w j ≤ p * (D+1)) :
    dualHeight w ≤ Real.log p + Real.log (D+1 : ℕ) := by
  have h : univ.sup w / univ.gcd w ≤ p * (D+1) :=
    (Nat.div_le_self ..).trans (Finset.sup_le fun j _ => hw j)
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [← Real.log_mul hp'.ne' (by positivity),← Nat.cast_mul]
  simp only [dualHeight,Metrics.projective,Int.natAbs_natCast]
  apply Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
  exact max_le (by exact_mod_cast Nat.mul_pos hp.pos (Nat.succ_pos D)) (Nat.cast_le.mpr h)

/-- Monomial restrictions on the given affine family and good reductions
of points on transverse hyperplanes. -/
structure Family (P : Type) (N : ℕ) where
  fibre : ℕ → Set P
  degree : ℕ → (P → ℚ) → Prop
  transverse : ℕ → (p : ℕ) → (Fin (N+1) → ZMod p) → P → Prop
  coord : P → Fin (N+1) → ℤ
  onPlane : ∀ k p w x, transverse k p w x → ∑ i, w i * (coord x i : ZMod p) = 0

namespace Family

variable (F : Family P N)

def Spanning (X : ℕ → ℝ) (A : ℕ → Finset P) (lam μ : ℝ) : Prop :=
  ∀ D n₀ : ℕ, ∀ᶠ k in atTop, ∃ p : ℕ,
    p.Prime ∧ n₀ ≤ p ∧ X k ^ lam ≤ (p : ℝ) ∧ (p : ℝ) ≤ X k ^ μ ∧
    ∃ w : Fin (N+1) → ZMod p, w ≠ 0 ∧ ∃ B : Finset P, B ⊆ A k ∧
      (∀ x ∈ B, F.transverse k p w x) ∧ (∀ f : P → ℚ, F.degree D f →
        (∀ x ∈ B, f x = 0) → ∀ x ∈ F.fibre k, f x = 0)

/-- A polynomial separating a fixed open. The bound on the degree is fixed
before the prime. Its coefficients may be specialised at each parameter. -/
def Separates (l : Filter (Input P s N)) : Prop :=
  ∀ S ∈ l, ∃ D : ℕ, ∀ᶠ k in atTop, ∃ Φ : (Fin s → P) → (Fin (N+1) → ℕ) → ℚ,
    (∀ x j w, F.degree D (fun z => Φ (Function.update x j z) w)) ∧
    (∀ x, ∃ f : MvPolynomial (Fin (N+1)) ℚ, f.totalDegree ≤ D ∧
      ∀ w, Φ x w = MvPolynomial.eval (fun i => (w i : ℚ)) f) ∧
    (∃ x w, (∀ j, x j ∈ F.fibre k) ∧ Φ x w ≠ 0) ∧
    ∀ x w, (∀ j, x j ∈ F.fibre k) → w ≠ 0 → Φ x w ≠ 0 → Input.mk k x w ∈ S

def enters (q : Input P s N) (p : ℕ) : Prop :=
  (fun i => (q.w i : ZMod p)) ≠ 0 ∧
    ∀ j, F.transverse q.k p (fun i => (q.w i : ZMod p)) (q.site j)

theorem choose {l : Filter (Input P s N)} (hl : F.Separates l)
    (hsp : F.Spanning X A lam μ) (hX : ∀ k, 0 < X k)
    (hA : ∀ k, ∀ x ∈ A k, x ∈ F.fibre k) {S : Set (Input P s N)} (hS : S ∈ l)
    (n₀ : ℕ) :
    ∃ B : ℝ, ∀ᶠ k in atTop, ∃ q ∈ S, ∃ p : ℕ,
      q.k = k ∧ p.Prime ∧ n₀ ≤ p ∧ lam * Real.log (X k) ≤ Real.log p ∧
      dualHeight q.w ≤ μ * Real.log (X k) + B ∧
      (∀ j, q.site j ∈ A k) ∧ F.enters q p := by
  obtain ⟨D,hD⟩ := hl S hS
  refine ⟨Real.log (D+1 : ℕ),?_⟩
  filter_upwards [hD,hsp D n₀] with k hΦ hp
  obtain ⟨Φ,hs,hw,hne,hop⟩ := hΦ
  obtain ⟨p,hp,hn,hlam,hμ,w,hw₀,B,hB,ht,hspan⟩ := hp
  obtain ⟨x,v,hx,hv,hbox,hv₀,hval⟩ :=
    NewPoints.lift_tuple hp w hw₀ B _ _ hspan Φ hs hw hne
  have hxA (j) := hB (hx j)
  refine ⟨⟨k,x,v⟩,hop x v (fun j => hA k _ (hxA j)) hv₀ hval,
    p,rfl,hp,hn,?_,?_,hxA,?_⟩
  · rw [← Real.log_rpow (hX k)]
    exact Real.log_le_log (Real.rpow_pos_of_pos (hX k) _) hlam
  · have hb := Real.log_le_log (Nat.cast_pos.mpr hp.pos) hμ
    rw [Real.log_rpow (hX k)] at hb
    exact (dualHeight_le hp v hbox).trans (add_le_add hb le_rfl)
  · simp only [enters,funext hv]
    exact ⟨hw₀,fun j => ht _ (hx j)⟩

end Family

end

section

open Finset BoxMoments

variable {s N : ℕ}

/-- The derivative in each site is nonzero by transversality. The common
directions (the parameter and the dual variable) may be held fixed. This
works also when two sites represent the same point. -/
theorem incidence_surjective {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (D : Fin s → V →ₗ[K] K) (L : W →ₗ[K] (Fin s → K))
    (ht : ∀ j, D j ≠ 0) :
    Function.Surjective (fun x : (Fin s → V) × W => fun j => D j (x.1 j) + L x.2 j) := by
  have hn (j : Fin s) : ∃ v, D j v ≠ 0 := by
    by_contra! h
    exact ht j (LinearMap.ext h)
  choose v hv using hn
  intro y
  refine ⟨⟨fun j => (y j / D j (v j)) • v j,0⟩,?_⟩
  funext j
  simp only [map_smul,smul_eq_mul,map_zero,Pi.zero_apply,add_zero]
  exact div_mul_cancel₀ _ (hv j)

variable {P U : Type}

namespace Family

variable (F : Family P N)

def equations (q : Input P s N) (j : Fin s) : ℤ :=
  ∑ i, (q.w i : ℤ) * F.coord (q.site j) i

/-- The exact integral equations on the good affine chart. -/
theorem enters_dvd {q : Input P s N} {p : ℕ} (hp : F.enters q p) (j : Fin s) :
    (p : ℤ) ∣ F.equations q j := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp only [equations,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  exact F.onPlane _ _ _ _ (hp.2 j)

/-- The exceptional metric is supplied by the pullback of the incidence
ideal. The lower bound is obtained from the integral equations and the
local height comparison for a generating family. -/
structure Blowup (base : U → Input P s N) where
  E : Birational.Section U
  cutoff : ℕ
  generated : Birational.Generators E
    (fun p z => cutoff ≤ p ∧ F.enters (base z) p)
    (fun z => F.equations (base z))

variable {F} {base : U → Input P s N}

theorem Blowup.exceptional (B : F.Blowup base) (hs : 1 ≤ s) :
    ∃ C : ℝ, ∀ (z : U) (p : ℕ), p.Prime → B.cutoff ≤ p → F.enters (base z) p →
      Real.log p ≤ B.E.effective.height z + C := by
  let : NeZero s := ⟨Nat.ne_of_gt hs⟩
  obtain ⟨C,_,hC⟩ := B.E.effective.lower B.generated.frames
  refine ⟨C,fun z p hp hn ht => hC z p hp.pos ?_ (F.enters_dvd ht)⟩
  intro q hq
  rw [hp.primeFactors,mem_singleton] at hq
  subst q
  exact ⟨hn,ht⟩

end Family

end

end BeyondBox.NewDiscriminant
