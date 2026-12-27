module

public import BeyondBox.SpecializationFields.Plane
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Separable binary forms and nonsingular comparison surfaces
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SpecializationFields

/-- Factorization over the geometric field, with one factor per projective root. -/
structure SplitForm (K : Type*) [Field K] (r : ℕ) where
  root : Fin r → Plane K
  nonzero : ∀ i, root i ≠ 0
  distinct : ∀ i j, i ≠ j → wedge (root i) (root j) ≠ 0
  scale : K
  scale_ne : scale ≠ 0

namespace SplitForm

variable {K : Type*} [Field K] {r : ℕ} (F G : SplitForm K r)

def eval (x : Plane K) : K := F.scale * ∏ i, wedge (F.root i) x

/-- Directional derivative by the product rule. -/
def deriv (x v : Plane K) : K :=
  F.scale * ∑ i, wedge (F.root i) v * ∏ j ∈ univ.erase i, wedge (F.root j) x

theorem eval_zero_iff (x : Plane K) : F.eval x = 0 ↔ ∃ i, wedge (F.root i) x = 0 := by
  simp [eval, F.scale_ne, Finset.prod_eq_zero_iff]

@[simp] theorem eval_root (i : Fin r) : F.eval (F.root i) = 0 :=
  (F.eval_zero_iff _).mpr ⟨i, wedge_self _⟩

theorem euler (x : Plane K) : F.deriv x x = (r : K) * F.eval x := by
  unfold deriv eval
  have h (i : Fin r) : wedge (F.root i) x * ∏ j ∈ univ.erase i, wedge (F.root j) x =
      ∏ j, wedge (F.root j) x := by
    exact mul_prod_erase _ (fun j => wedge (F.root j) x) (mem_univ i)
  simp_rw [h]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem roots_span (hr : 3 ≤ r) (v : Plane K)
    (h : ∀ i, wedge (F.root i) v = 0) : v = 0 := by
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  by_contra hv
  apply F.distinct i j hij
  apply wedge_trans hv (h i)
  rw [wedge_swap, h j, neg_zero]

/-- A simultaneous critical point on the affine cone must be the origin. -/
theorem nonsingular [CharZero K] (hr : 3 ≤ r) (x : Plane K)
    (h : ∀ v, F.deriv x v = 0) : x = 0 := by
  have he := h x
  rw [F.euler] at he
  obtain ⟨i, hi⟩ := (F.eval_zero_iff x).mp
    ((mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (by omega)))
  by_contra hx
  have hn : ∏ j ∈ univ.erase i, wedge (F.root j) x ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro j hj hz
    apply F.distinct j i (mem_erase.mp hj).1
    apply wedge_trans hx hz
    rw [wedge_swap, hi, neg_zero]
  have aux (v : Plane K) : wedge (F.root i) v = 0 := by
    have hv := h v
    unfold deriv at hv
    rw [sum_eq_single_of_mem i (mem_univ _)] at hv
    · exact (mul_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left F.scale_ne)).resolve_right hn
    · intro j _ hj
      rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj, mem_univ i⟩) hi, mul_zero]
  apply F.nonzero i
  exact Prod.ext (by simpa [wedge] using aux (0,1)) (by simpa [wedge] using aux (1,0))

/-- Smoothness of the surface cut out by b F(x) - a G(y), stated
using its two blocks of partial derivatives. -/
def SmoothComparison (a b : K) : Prop :=
  ∀ x y : Plane K, (∀ v, b * F.deriv x v = 0) → (∀ w, a * G.deriv y w = 0) →
    x = 0 ∧ y = 0

theorem smooth_comparison [CharZero K] (hr : 3 ≤ r) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    F.SmoothComparison G a b := by
  intro x y hx hy
  exact ⟨F.nonsingular hr x fun v => (mul_eq_zero.mp (hx v)).resolve_left hb,
    G.nonsingular hr y fun v => (mul_eq_zero.mp (hy v)).resolve_left ha⟩

/-- A nonzero value constant on an affine line forces its direction to vanish.
Each linear factor would otherwise vanish somewhere on that line. -/
theorem constant_direction (hr : 3 ≤ r) (y v : Plane K)
    (h : ∀ t : K, F.eval (y + t • v) ≠ 0) : v = 0 := by
  apply F.roots_span hr
  intro i
  by_contra hn
  apply h (-wedge (F.root i) y / wedge (F.root i) v)
  apply (F.eval_zero_iff _).mpr
  exact ⟨i, by rw [wedge_add, wedge_smul, div_mul_cancel₀ _ hn, add_neg_cancel]⟩

abbrev Transform (K : Type*) [Field K] := Plane K ≃ₗ[K] Plane K

/-- A geometric line in the comparison surface, parametrized on its affine cone. -/
def OnLine (x y : Plane K) : Prop :=
  ∃ (q : K) (_ : q ≠ 0) (A B : Plane K →ₗ[K] Plane K),
    (∀ z, A z = 0 → B z = 0 → z = 0) ∧
    (∀ z, G.eval (B z) = q * F.eval (A z)) ∧
    ∃ z, A z = x ∧ B z = y

def Matches (M : Transform K) : Prop :=
  ∃ q : K, q ≠ 0 ∧ ∀ x, G.eval (M x) = q * F.eval x

theorem line_is_graph (hr : 3 ≤ r) {x y : Plane K}
    (hx : F.eval x ≠ 0) (hy : G.eval y ≠ 0) (hl : F.OnLine G x y) :
    ∃ M : Transform K, F.Matches G M ∧ M x = y := by
  obtain ⟨q, hq, A, B, hj, he, z, rfl, rfl⟩ := hl
  have ha : Function.Injective A := by
    intro x y hxy
    let u := x - y
    have hu : A u = 0 := by rw [show u = x - y from rfl, map_sub, hxy, sub_self]
    apply sub_eq_zero.mp
    apply hj u hu
    apply G.constant_direction hr (B z)
    intro t
    rw [← B.map_smul, ← B.map_add, he, A.map_add, A.map_smul, hu, smul_zero, add_zero]
    exact mul_ne_zero hq hx
  have hb : Function.Injective B := by
    intro x y hxy
    let u := x - y
    have hu : B u = 0 := by rw [show u = x - y from rfl, map_sub, hxy, sub_self]
    apply sub_eq_zero.mp
    refine hj u ?_ hu
    apply F.constant_direction hr (A z)
    intro t hn
    rw [← A.map_smul, ← A.map_add] at hn
    have hm := he (z + t • u)
    rw [B.map_add, B.map_smul, hu, smul_zero, add_zero, hn, mul_zero] at hm
    exact hy hm
  let a := LinearEquiv.ofInjectiveEndo A ha
  let b := LinearEquiv.ofInjectiveEndo B hb
  refine ⟨a.symm.trans b, ⟨q, hq, ?_⟩, ?_⟩
  · intro v
    change G.eval (B (a.symm v)) = q * F.eval v
    rw [he]
    change q * F.eval (a (a.symm v)) = _
    rw [a.apply_symm_apply]
  · change b (a.symm (a z)) = b z
    rw [a.symm_apply_apply]

def Encodes (f : Fin r → Fin r) (M : Transform K) : Prop :=
  ∀ i, wedge (G.root (f i)) (M (F.root i)) = 0

theorem has_code {M : Transform K} (h : F.Matches G M) :
    ∃ f, F.Encodes G f M := by
  obtain ⟨q, _, he⟩ := h
  have aux (i : Fin r) : ∃ j, wedge (G.root j) (M (F.root i)) = 0 :=
    (G.eval_zero_iff _).mp (by rw [he, F.eval_root, mul_zero])
  choose f hf using aux
  exact ⟨f, hf⟩

theorem common_code (hr : 3 ≤ r) {f : Fin r → Fin r} {M N : Transform K}
    (hM : F.Encodes G f M) (hN : F.Encodes G f N) (x : Plane K) :
    wedge (M x) (N x) = 0 := by
  have same (i : Fin r) : wedge (M (F.root i)) (N (F.root i)) = 0 := by
    apply wedge_trans (G.nonzero (f i)) _ (hN i)
    rw [wedge_swap, hM i, neg_zero]
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  let k : Fin r := ⟨2, by omega⟩
  exact three_point_rigidity M N (F.distinct i j (by simp [i,j]))
    (F.distinct i k (by simp [i,k])) (F.distinct k j (by simp [k,j]))
    (same i) (same j) (same k) x

/-- A single finite set of projective graphs works simultaneously for
all nonzero coefficients defining the comparison surface. -/
theorem finite_graphs (hr : 3 ≤ r) :
    ∃ S : Finset (Transform K), (∀ M ∈ S, F.Matches G M) ∧
      ∀ x y, F.eval x ≠ 0 → G.eval y ≠ 0 → F.OnLine G x y →
        ∃ M ∈ S, wedge (M x) y = 0 := by
  let Codes := {f : Fin r → Fin r // ∃ M, F.Matches G M ∧ F.Encodes G f M}
  have aux (f : Codes) : ∃ M, F.Matches G M ∧ F.Encodes G f.1 M := f.2
  choose rep hm hc using aux
  refine ⟨univ.image rep, ?_, ?_⟩
  · intro M hM
    obtain ⟨f, _, rfl⟩ := mem_image.mp hM
    exact hm f
  · intro x y hx hy hl
    obtain ⟨N, hN, rfl⟩ := F.line_is_graph G hr hx hy hl
    obtain ⟨f, hf⟩ := F.has_code G hN
    let c : Codes := ⟨f, N, hN, hf⟩
    exact ⟨rep c, mem_image_of_mem rep (mem_univ c), F.common_code G hr (hc c) hf x⟩

end SplitForm

end BeyondBox.SpecializationFields
