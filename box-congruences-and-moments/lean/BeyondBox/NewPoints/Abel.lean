module

public import BeyondBox.NewPoints.Pencil

/-!
# Retention of the canonical height and the projective refinement
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.MovingSupports
open scoped Classical

namespace BeyondBox.NewPoints

section

variable {P Y V U Z W : Type} {S : SupportSystem P Y} {h : P → ℝ}

/-- V models rational effective divisors in the fixed projective embedding,
Z projective subsets, and W their positive-dimensional geometrically integral
subvarieties. The effectivity predicate refers to K+cH on a resolution. -/
structure Projective (V Z W : Type) where
  height : V → ℝ
  degree : Z → ℕ
  points : Z → Set V
  subs : Z → Set W
  dim : W → ℕ
  effective : W → ℝ → Prop
  monotone : ∀ w a b, a ≤ b → effective w a → effective w b

/-- The projective estimate used from Barreto and Price, Theorem 3.1
and Corollary 1.4. It is uniform in the equations of the variety. -/
def Projective.Estimate (p : Projective V Z W) : Prop :=
  ∀ B : ℕ, ∀ c : ℝ, (∃ u : ℚ, (u : ℝ) = c) → 0 ≤ c →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ z : Z, p.degree z ≤ B → (∀ w ∈ p.subs z, p.effective w c) →
    ∀ H : ℝ, 2 ≤ H → ∀ A : Finset V,
      (∀ v ∈ A, v ∈ p.points z ∧ p.height v ≤ H) → (A.card : ℝ) ≤ C * H^(c+ε)

/-- Geometric input to the refined exponent. U represents Abel images.
The degree on a complete linear system is q times k, with k = 2g-2.
The finite map, height comparison and Mordell--Weil constant are fixed. -/
structure Abel (S : SupportSystem P Y) (h : P → ℝ) (p : Projective V Z W)
    (U : Type) (k : ℝ) where
  div : P → V
  pic : V → U
  slice : Y → U → Z
  q : ℝ
  C : ℝ
  D : ℝ
  pos : 0 < q
  degree_rat : ∃ t : ℚ, (t : ℝ) = q*k
  large : 2 ≤ C
  fibres : 0 < D
  finite : ∀ A : Finset P, ∀ v, (∀ x ∈ A, div x = v) → (A.card : ℝ) ≤ D
  compare : ∀ x, p.height (div x) ≤ C * Real.exp (q * h x)
  on_slice : ∀ y x, x ∈ S.points y → div x ∈ p.points (slice y (pic (div x)))
  bezout : ∀ B, ∃ L, ∀ y, S.degree y ≤ B → ∀ u, p.degree (slice y u) ≤ L
  dimension : ∀ y u w, w ∈ p.subs (slice y u) → p.dim w ≤ S.dim y
  projection : ∀ y u w, w ∈ p.subs (slice y u) →
    p.effective w (((p.dim w : ℝ) + 1) / (q*k))
  mordellWeil : ∃ (D : ℝ) (l : ℕ), 0 < D ∧
    ∀ H : ℝ, 0 ≤ H → ∀ A : Finset P, (∀ x ∈ A, h x ≤ H) →
      ((A.image (pic ∘ div)).card : ℝ) ≤ D * (1+H)^l

/-- Absorb a fixed polylogarithmic Mordell--Weil loss into an arbitrarily
small power. The bound is uniform even at logarithmic height zero. -/
theorem poly_exp (l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ H : ℝ, 0 ≤ H → (1+H)^l ≤ K * Real.exp (ε*H) := by
  let t := (l : ℝ) + 1
  let a := ε / t
  have ht : 0 < t := by unfold t; positivity
  have ha : 0 < a := div_pos hε ht
  refine ⟨(1 + 1/a)^l, by positivity, ?_⟩
  intro H hH
  have h1 : 1 + H ≤ (1 + 1/a) * Real.exp (a*H) := by
    calc
      _ ≤ (1+1/a) * (a*H + 1) := by
        have he : (1+1/a) * (a*H+1) = 1 + H + (a*H + 1/a) := by field_simp; ring
        rw [he]
        exact le_add_of_nonneg_right (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  have h2 : (l : ℝ) * a ≤ ε := by
    unfold a t
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  calc
    _ ≤ ((1 + 1/a) * Real.exp (a*H))^l := pow_le_pow_left₀ (by positivity) h1 _
    _ = (1 + 1/a)^l * Real.exp (l * (a*H)) := by rw [mul_pow, Real.exp_natCast_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 hH

variable {p : Projective V Z W} {k : ℝ}

/-- The same estimate applies to each intersection even when the support
and the Abel fibre both move. -/
theorem Abel.on_fibre (a : Abel S h p U k) (hp : p.Estimate) (hk : 0 < k)
    (r B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y, S.dim y = r → S.degree y ≤ B →
      ∀ H : ℝ, 0 ≤ H → ∀ A : Finset P, (∀ x ∈ A, x ∈ S.points y ∧ h x ≤ H) →
      ∀ u, (∀ x ∈ A, a.pic (a.div x) = u) →
        (A.card : ℝ) ≤ C * Real.exp ((a.q * (((r : ℝ)+1)/(a.q*k)+δ)) * H) := by
  let c := ((r : ℝ)+1)/(a.q*k)
  have hq := a.pos
  have hc : 0 ≤ c := by unfold c; positivity
  obtain ⟨L,hL⟩ := a.bezout B
  obtain ⟨t,ht⟩ := a.degree_rat
  have hrat : ∃ u : ℚ, (u : ℝ) = c := by
    refine ⟨((r : ℚ)+1)/t, ?_⟩
    push_cast
    rw [ht]
  obtain ⟨K,hK,hcount⟩ := hp L c hrat hc δ hδ
  have hC : 0 < a.C := by linarith [a.large]
  have hD := a.fibres
  refine ⟨K * a.C^(c+δ) * a.D, by positivity, ?_⟩
  intro y hy hb H hH A ha u hu
  have heff (w) (hw : w ∈ p.subs (a.slice y u)) : p.effective w c := by
    apply p.monotone _ _ _ _ (a.projection y u w hw)
    exact div_le_div_of_nonneg_right (add_le_add
      (Nat.cast_le.mpr ((a.dimension y u w hw).trans_eq hy)) le_rfl) (by positivity)
  have hscale : 2 ≤ a.C * Real.exp (a.q*H) :=
    a.large.trans (le_mul_of_one_le_right hC.le (Real.one_le_exp (by positivity)))
  have hN := hcount _ (hL y hb u) heff _ hscale (A.image a.div) (by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    refine ⟨by rw [← hu x hx]; exact a.on_slice y x (ha x hx).1, (a.compare x).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ha x hx).2 hq.le)) hC.le)
  calc
    _ ≤ ((A.image a.div).card : ℝ) * a.D :=
      count_fibres A a.div fun v _ => a.finite _ v (fun _ hx => (mem_filter.mp hx).2)
    _ ≤ K * (a.C * Real.exp (a.q*H))^(c+δ) * a.D := mul_le_mul_of_nonneg_right hN hD.le
    _ = _ := by
      rw [Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul]
      change _ = K * a.C^(c+δ) * a.D * Real.exp (a.q * (c+δ) * H)
      rw [show a.q * H * (c + δ) = a.q * (c+δ) * H by ring]
      ring

end

section

variable {P Y V U Z W : Type} {S : SupportSystem P Y} {h : P → ℝ}
  {disc : P → ℕ} {p : Projective V Z W} {k β b₀ : ℝ} {n g : ℕ}

/-- Counting in the low-height region using the Abel fibres. -/
theorem Abel.low (a : Abel S h p U k) (hp : p.Estimate) (hk : 0 < k)
    (hb : 0 ≤ β) : LowBound S h (fun r => β*k/(r+1 : ℝ)) β := by
  intro r B hr ε hε
  let t := β*k/(r+1 : ℝ)
  let c := ((r : ℝ)+1)/(a.q*k)
  let δ := ε / ((1+a.q) * t + 1)
  have ht : 0 ≤ t := by unfold t; positivity
  have hq := a.pos
  have hδ : 0 < δ := by unfold δ; positivity
  have hcost : (δ + a.q*(c+δ))*t ≤ β + ε := by
    have he : a.q*c*t = β := by unfold c t; field_simp
    have he' : δ * ((1+a.q)*t+1) = ε := div_mul_cancel₀ ε (by positivity)
    linarith
  obtain ⟨M,l,hM,hm⟩ := a.mordellWeil
  obtain ⟨J,hJ,hj⟩ := poly_exp l hδ
  obtain ⟨K,hK,hf⟩ := a.on_fibre hp hk r B hδ
  refine ⟨M*J*K, by positivity, ?_⟩
  intro X hx y hy hB A hA
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  let H := t * Real.log X
  have hH : 0 ≤ H := mul_nonneg ht (Real.log_nonneg hx1)
  have hpoints (x) (hx : x ∈ A) : x ∈ S.points y ∧ h x ≤ H :=
    ⟨(hA x hx).1, (hA x hx).2.le⟩
  have hpic : ((A.image (a.pic ∘ a.div)).card : ℝ) ≤ M * (J * Real.exp (δ*H)) :=
    (hm H hH A fun x hx => (hpoints x hx).2).trans
      (mul_le_mul_of_nonneg_left (hj H hH) hM.le)
  have hslice : (A.card : ℝ) ≤ ((A.image (a.pic ∘ a.div)).card : ℝ) *
      (K * Real.exp ((a.q*(c+δ))*H)) := by
    apply count_fibres
    intro u _
    apply hf y hy hB H hH
    · exact fun x hx => hpoints x (mem_filter.mp hx).1
    exact fun _ hx => (mem_filter.mp hx).2
  calc
    _ ≤ (M * (J * Real.exp (δ*H))) * (K * Real.exp ((a.q*(c+δ))*H)) :=
      hslice.trans (mul_le_mul_of_nonneg_right hpic (by positivity))
    _ = M*J*K * X^((δ + a.q*(c+δ))*t) := by
      rw [Real.rpow_def_of_pos hx0, show Real.log X * ((δ + a.q*(c+δ))*t) =
        δ*H + a.q*(c+δ)*H by unfold H; ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 hcost) (by positivity)

/-- Elimination of the height variable before forgetting the support
dimension. This also records the sharper intermediate exponent. -/
theorem eliminate_height {t γ : ℝ} {r : ℕ}
    (hn : 0 < n) (hk : 0 < k)
    (h₁ : γ + ((r : ℝ)/n) * t ≤ b₀)
    (h₂ : γ ≤ ((r : ℝ)+1) * t / k) :
    γ ≤ b₀*n*(r+1) / (n*(r+1) + r*k : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h₁' : γ * n + r*t ≤ b₀*n := by
    have e := mul_le_mul_of_nonneg_right h₁ hn'.le
    rw [add_mul, mul_right_comm ((r : ℝ)/n) t _, div_mul_cancel₀ _ hn'.ne'] at e
    exact e
  have h₂' := (le_div_iff₀ hk).mp h₂
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₁' (by positivity : 0 ≤ (r : ℝ)+1),
    mul_le_mul_of_nonneg_right h₂' (Nat.cast_nonneg r : 0 ≤ (r : ℝ))]

/-- The strongest new point estimate. The projective estimate and Abel
geometry appear separately from the comparison on the product. -/
theorem refined_bound (hd : S.Decomposition) (hn : 0 < n) (hg : 2 ≤ g)
    (hb : 0 ≤ b₀) (hc : ProductControl S disc h AllPoints n b₀ 0)
    (a : Abel S h p U (2*g-2 : ℝ)) (hp : p.Estimate) :
    PointBound disc AllPoints (b₀*n / (n+g-1 : ℝ)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hkg : 0 < (2*g-2 : ℝ) := by linarith
  have hg₁ : 0 < (g : ℝ)-1 := by linarith
  have hden : 0 < (n+g-1 : ℝ) := by linarith
  let β := b₀*n / (n+g-1 : ℝ)
  have hβ : 0 ≤ β := by unfold β; positivity
  refine count_of_low hd (fun _ _ => trivial) hc hβ ?_ (a.low hp hkg hβ) ?_
  · intro r _
    positivity
  · intro r hr
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have ht : 1 ≤ (r : ℝ)*2/(r+1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc
      b₀ = β + β / n * (g-1 : ℝ) := by
        unfold β
        field_simp
        ring
      _ ≤ β + β / n * (g-1 : ℝ) * ((r : ℝ)*2/(r+1)) :=
        add_le_add le_rfl (le_mul_of_one_le_right (by positivity) ht)
      _ = _ := by ring

theorem quadratic_refined (g : ℕ) :
    (1/2 : ℝ) * 2 / (2 + g - 1 : ℝ) = 1 / (g+1 : ℝ) := by
  rw [show (2 + g - 1 : ℝ) = g + 1 by ring]
  norm_num

end

end BeyondBox.NewPoints
