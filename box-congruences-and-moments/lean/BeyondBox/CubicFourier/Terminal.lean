module

public import BeyondBox.CubicFourier.Kernel
public import BeyondBox.CubicFourier.Completion
public import Mathlib.Tactic.Abel
public import BeyondBox.CubicFourier.Centered
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The four-corner bound for the actual branch-cubic character sums
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open SquareAlgebra Icosahedron
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

theorem G_conj (x : Plane (p ^ 2)) (c : ZMod (p ^ 2)) : conj (G x c) = G x (-c) := by
  have h : 0 < ringChar (ZMod (p ^ 2)) := by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos _
  simp only [G, map_sum, AddChar.starComp_apply h, AddChar.inv_apply, mul_neg]

def rootCount (x : Plane p) : ℕ :=
  if x.1 * J x.1 x.2 ≠ 0 then #{v : ZMod p | R x.1 x.2 v = 0} else 0

theorem G_zero (hp : 5 ≤ p) (x : Plane (p ^ 2)) : G x 0 = rootCount (red x) := by
  have e : G x 0 = (#(roots x) : ℂ) := by simp [G]
  rw [e, rootCount, red]
  by_cases h : valid x
  · have h' := h
    rw [valid, map_mul, reduce_J] at h'
    simp only [roots, h, true_and, h', ne_eq, not_false_eq_true, ite_true, roots_card_eq hp _ _ h]
  · have h' : reduce p x.1 * J (reduce p x.1) (reduce p x.2) = 0 := by
      rw [valid, map_mul, reduce_J, not_ne_iff] at h
      exact h
    simp [roots, h, h']

variable {X : Type*} [AddCommGroup X]

/-- The affine substitution in the two short variables. -/
structure Site (X : Type*) [AddCommGroup X] (p : ℕ) where
  map : X →+ Plane (p ^ 2)
  offset : Plane (p ^ 2)

namespace Site

def atPoint (F : Site X p) (x : X) := F.map x + F.offset

def factor (F : Site X p) (c : ZMod (p ^ 2)) (x : X) : ℂ := G (F.atPoint x) c

theorem period (F : Site X p) (c : ZMod (p ^ 2)) {t : X} (ht : F.map t = 0) (x : X) :
    F.factor c (x + t) = F.factor c x := by simp [factor, atPoint, ht]

theorem red_period (F : Site X p) (hp : 5 ≤ p) {t : X} (ht : red (F.map t) = 0) (x : X) :
    F.factor 0 (x + t) = F.factor 0 x := by
  have h1 : reduce p (F.map t).1 = 0 := congrArg Prod.fst ht
  have h2 : reduce p (F.map t).2 = 0 := congrArg Prod.snd ht
  simp [factor, atPoint, G_zero hp, red, h1, h2]

theorem center_bound (F : Site X p) (hp : 5 ≤ p) (x : X) :
    ‖center (F.factor 0) x‖ ≤ 3 := by
  have h := G_bound hp (F.atPoint x) 0
  rw [G_zero hp, Complex.norm_natCast] at h
  rw [center, factor, G_zero hp]
  simpa using CubicFourier.center_bound (Nat.cast_nonneg _) h

def corners (F : Site X p) (a b u v : X) : Quad (Plane (p ^ 2)) :=
  ((F.map (u + a), F.map (u + b)), (F.map (v + a), F.map (v + b)))

theorem corners_eq (F : Site X p) (w : X → ℂ) (c : ZMod (p ^ 2)) (a b u v x : X) :
    corr (corr (fun z => w z * F.factor c z) a b) u v x =
      corr (corr w a b) u v x * K (F.corners a b u v) c (F.atPoint x) := by
  have tr (a u) : F.atPoint (x + u + a) = F.atPoint x + F.map (u + a) := by
    simp only [atPoint, map_add]
    abel
  simp only [corr, map_mul, starRingEnd_self_apply]
  simp only [factor, tr, K, corners, G_conj]
  ring

end Site

variable {S : Finset X} {w : X → ℂ} {M A δ B : ℝ}

def terminalLoss (B : ℝ) (d : ℕ) : ℝ := B * (4 * d + (d : ℝ) ^ 3)

/-- The geometric input concerns components of the gradient fibres, independent
of the weight. The smooth weight estimates are independent of the cubic. -/
structure SquareInput (W : Windows X (Plane p) S w M A δ) (F : Site X p) (B : ℝ) (d : ℕ) : Prop where
  red_eq : ∀ t, red (F.map t) = W.π t
  mass : ∀ a ∈ W.T, ∀ b ∈ W.T, ∀ u ∈ W.U, ∀ v ∈ W.U,
    SmoothMass S (corr (corr w a b) u v) F.atPoint A B
  geometry : ∀ (b : Quad (Plane (p ^ 2))) (c : ZMod (p ^ 2)), reduce p c ≠ 0 →
    Separated (red b.1.1) (red b.1.2) (red b.2.1) (red b.2.2) →
    Nonempty (Components (rootPacket b c).points (fun i => (rootPacket b c).target i.1 i.2)
      (Fin d) p d)

theorem terminal_four {W : Windows X (Plane p) S w M A δ} {F : Site X p} {d : ℕ}
    (hp : 5 ≤ p) (hB : 0 ≤ B) (h : SquareInput W F B d)
    (h₁ : (p : ℝ) ^ 2 ≤ 4 * A * (δ ^ 2) ^ 2) (h₂ : 1 / (p : ℝ) ≤ (δ ^ 2) ^ 2)
    (c : ZMod (p ^ 2)) (hc : reduce p c ≠ 0) :
    Four W (F.factor c) (terminalLoss B d) := by
  intro a ha b hb u hu v hv hs
  simp_rw [F.corners_eq]
  obtain ⟨geom⟩ := h.geometry (F.corners a b u v) c hc (by simpa only [Site.corners, h.red_eq] using hs)
  refine (completion W.hA hB (h.mass a ha b hb u hu v hv) _ (rootPacket_realizes hp _ c) geom).trans ?_
  have hA := W.hA
  calc
    _ = B * ((d : ℝ) * p ^ 2 + d ^ 3 * A * (1 / p)) := by ring
    _ ≤ B * ((d : ℝ) * (4 * A * (δ ^ 2) ^ 2) + d ^ 3 * A * (δ ^ 2) ^ 2) := by gcongr
    _ = _ := by unfold terminalLoss; ring

end BeyondBox.CubicFourier

namespace BeyondBox.CubicFourier

open SquareAlgebra Icosahedron
open scoped ComplexConjugate

variable {X : Type*} {p : ℕ} [Fact p.Prime]

def Factors (S : Finset X) (w : X → ℂ) (r : X → Plane p) (a b : ZMod p → ℂ) : Prop :=
  ∀ t : Plane p, (∑ x ∈ S, if r x = t then w x else 0) = a t.1 * b t.2

theorem factor_sum {S : Finset X} {w : X → ℂ} {r : X → Plane p} {a b : ZMod p → ℂ}
    (h : Factors S w r a b) (f : Plane p → ℂ) :
    (∑ x ∈ S, w x * f (r x)) = ∑ u, ∑ v, a u * b v * f (u,v) := by
  have he (x : X) : w x * f (r x) =
      ∑ t : Plane p, (if r x = t then w x else 0) * f t := by simp [ite_mul]
  simp_rw [he]
  rw [sum_comm]
  unfold Factors at h
  simp_rw [← sum_mul, h]
  exact Fintype.sum_prod_type _

theorem count_cap (hp : 5 ≤ p) (x : Plane p) : rootCount x ≤ 3 := by
  unfold rootCount
  split_ifs
  · exact roots_card_field _ _ (three_ne_zero hp) _ fun _ hv => (mem_filter.mp hv).2
  · exact Nat.zero_le _

def rootRow (b : Fin 4 → Plane p) (u : ZMod p) (i : Fin 4) (v : ZMod p) : ℂ :=
  rootCount ((u,v) + b i)

def zeroKernel (b : Fin 4 → Plane p) (x : Plane p) : ℂ :=
  ∏ i, (rootRow b x.1 i x.2 - 1)

theorem zeroKernel_cap (hp : 5 ≤ p) (b : Fin 4 → Plane p) (x : Plane p) :
    ‖zeroKernel b x‖ ≤ 81 := by
  have hx (i : Fin 4) : ‖rootRow b x.1 i x.2 - 1‖ ≤ 3 := by
    have hc : (rootCount ((x.1,x.2) + b i) : ℝ) ≤ 3 := by exact_mod_cast count_cap hp _
    simpa only [rootRow, Complex.ofReal_natCast] using center_bound (Nat.cast_nonneg _) hc
  unfold zeroKernel
  rw [norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hx i)).trans ?_
  norm_num [prod_const]

variable [AddCommGroup X]

def zeroCorners (F : Site X p) (a b u v : X) : Fin 4 → Plane p :=
  ![red (F.map (u+a)), red (F.map (u+b)), red (F.map (v+a)), red (F.map (v+b))]

theorem corners_zero (F : Site X p) (hp : 5 ≤ p) (w : X → ℂ) (a b u v x : X) :
    corr (corr (fun z => w z * center (F.factor 0) z) a b) u v x =
      corr (corr w a b) u v x * zeroKernel (zeroCorners F a b u v) (red (F.atPoint x)) := by
  have tr (a u) : red (F.atPoint (x + u + a)) = red (F.atPoint x) + red (F.map (u + a)) := by
    ext <;> simp only [Site.atPoint, red, map_add, Prod.fst_add, Prod.snd_add] <;> abel
  simp only [corr, map_mul, starRingEnd_self_apply]
  simp [center, Site.factor, G_zero hp, tr, zeroKernel, rootRow, Fin.prod_univ_four, zeroCorners]
  ring

structure ReducedInput {S : Finset X} {w : X → ℂ} {M L δ : ℝ}
    (W : Windows X (Plane p) S w M (L ^ 2) δ) (F : Site X p) (B D : ℝ) : Prop where
  red_eq : ∀ t, red (F.map t) = W.π t
  mass : ∀ a ∈ W.T, ∀ b ∈ W.T, ∀ u ∈ W.U, ∀ v ∈ W.U, ∃ r s μ,
    Factors S (corr (corr w a b) u v) (fun x => red (F.atPoint x)) r s ∧ PeriodMass r s μ L B
  curves : ∀ b : Fin 4 → Plane p, Separated (b 0) (b 1) (b 2) (b 3) →
    ∃ E : Finset (ZMod p), (#E : ℝ) ≤ D ∧ ∀ x ∉ E, ∀ t : Finset (Fin 4), t.Nonempty →
      Nonempty (WeilModel t (rootRow b x) D)

def zeroLoss (B D : ℝ) : ℝ := B ^ 2 * (16 * (3 * D + 1) + D * 81 + 162)

theorem reduced_four {S : Finset X} {w : X → ℂ} {M L δ B D : ℝ}
    {W : Windows X (Plane p) S w M (L ^ 2) δ} {F : Site X p}
    (hp : 5 ≤ p) (hB : 0 ≤ B) (hD : 0 ≤ D) (hL : 0 ≤ L) (h : ReducedInput W F B D)
    (hsq : Real.sqrt p ≤ p * (δ ^ 2) ^ 2) (hone : 1 ≤ p * (δ ^ 2) ^ 2)
    (hshort : (p : ℝ) ≤ 2 * L * (δ ^ 2) ^ 2) :
    Four W (center (F.factor 0)) (zeroLoss B D) := by
  intro a ha b hb u hu v hv hs
  let t := zeroCorners F a b u v
  have hsep : Separated (t 0) (t 1) (t 2) (t 3) := by
    change Separated (red (F.map (u+a))) (red (F.map (u+b))) (red (F.map (v+a))) (red (F.map (v+b)))
    simpa only [h.red_eq] using hs
  obtain ⟨E,hE,models⟩ := h.curves t hsep
  obtain ⟨r,s,μ,hr,hw⟩ := h.mass a ha b hb u hu v hv
  have hg (x) (hx : x ∉ E) :
      ‖∑ y, zeroKernel t (x,y)‖ ≤ 16 * (3 * D + 1) * Real.sqrt p := by
    have he := centered_bound univ univ_nonempty (rootRow t x) hD
      (by rw [ZMod.card]; omega) (fun T _ ht => (models x hx T ht).some)
    simpa only [zeroKernel, card_univ, Fintype.card_fin, ZMod.card, mul_assoc,
      show (2 : ℝ) ^ 4 = 16 by norm_num] using he
  have htot := period_transfer hw hL hB (by norm_num : (0 : ℝ) ≤ 81)
    (by positivity : 0 ≤ 16 * (3 * D + 1) * Real.sqrt p) E (fun x y => zeroKernel t (x,y))
    (fun x y => zeroKernel_cap hp _ _) hg
  rw [ZMod.card] at htot
  simp_rw [corners_zero F hp]
  rw [factor_sum hr]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < p by exact_mod_cast (Fact.out : p.Prime).pos)
  refine htot.trans ?_
  have h₁ := mul_le_mul hE (show (1 : ℝ) ≤ p * (δ ^ 2) ^ 2 from hone) zero_le_one hD
  rw [mul_one] at h₁
  have h₂ : (p : ℝ) ^ 2 ≤ p * (2 * L * (δ ^ 2) ^ 2) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hshort (by positivity)
  calc
    _ ≤ B ^ 2 * (L ^ 2 * (16 * (3 * D + 1) * (p * (δ ^ 2) ^ 2) +
        D * (p * (δ ^ 2) ^ 2) * 81) + L * (p * (2 * L * (δ ^ 2) ^ 2)) * 81) := by gcongr
    _ = _ := by unfold zeroLoss; ring

end BeyondBox.CubicFourier
