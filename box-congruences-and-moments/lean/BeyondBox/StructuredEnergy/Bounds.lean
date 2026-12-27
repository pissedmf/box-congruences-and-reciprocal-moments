module

public import BeyondBox.StructuredEnergy.Hyperbola
public import BeyondBox.StructuredEnergy.Costs

/-!
# The plane and surface consequences of the area estimate at fixed parameters
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

open scoped Polynomial.Bivariate

open BeyondBox.ExpansionReduction

variable {p n d k : ℕ} [Fact p.Prime] {A B S : Finset (ZMod p)} {M ε : ℝ}

theorem plane_at (norm : PlaneLuroth (Geo p)) (proj : SmoothProjection (Geo p))
    (pc : AreaBound d k ε M) (hM : 0 < M) (hε : 0 < ε)
    (hp : n^2 ≤ p) (ha : Small A k) (hb : Small B k)
    (hA : A.card = n) (hB : B.card = n) :
    PlaneBudget (embed A) (embed B) d (planeFactor d k M * (n:ℝ)^ε * Real.sqrt n) := by
  intro F hi hn hd
  have hN := (card_pos.mpr ha.1).trans_eq hA
  have hN' : 1 ≤ (n:ℝ) := by exact_mod_cast hN
  have ht := Real.one_le_rpow hN' hε.le
  by_cases hchar : 2*d < p
  · have hc : ∀ m : ℕ, 0 < m → m ≤ 2*d → (m:Geo p) ≠ 0 := by
      intro m hm hmd he
      have hz : (m : ZMod p) = 0 := (up p).injective (by simpa using he)
      exact (Nat.not_dvd_of_pos_of_lt hm (hmd.trans_lt hchar)) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    have hd₁ : (2*d)^2 ≤ envelope d := by unfold envelope; omega
    have hd₂ : d ≤ envelope d := by unfold envelope; omega
    have h := nonlinear_bound norm proj hc (difference_size ha hA) (difference_size hb hB)
      (by positivity) (input_bound pc hN hp ha ha hA hA hd₁)
      (input_bound pc hN hp hb hb hB hB hd₁) (input_bound pc hN hp ha hb hA hB hd₂)
      hi hn hd
    push_cast at h
    exact h.trans (plane_scale hN' (by positivity) (by positivity) hM.le ht)
  · have hc : (planeSites (embed A) (embed B) F).card ≤ 2*d := by
      apply (card_filter_le _ _).trans
      rw [card_product,embed_card,embed_card,hA,hB,← sq]
      exact hp.trans (le_of_not_gt hchar)
    have h₁ : 2*(d:ℝ) ≤ planeFactor d k M := by
      unfold planeFactor
      exact le_add_of_nonneg_left (by positivity)
    have h₂ : 0 ≤ planeFactor d k M := le_trans (by positivity) h₁
    exact (show ((planeSites (embed A) (embed B) F).card:ℝ) ≤ 2*d by exact_mod_cast hc).trans
      (h₁.trans ((le_mul_of_one_le_right h₂ ht).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hN'))))

theorem surface_at (norm : PlaneLuroth (Geo p)) (proj : SmoothProjection (Geo p))
    (pc : AreaBound d k ε M) (hM : 0 < M) (hε : 0 < ε)
    (hp : n^2 ≤ p) (ha : Small A k) (hb : Small B k)
    (hA : A.card = n) (hB : B.card = n) (hS : S.card = n)
    {f : Geo p → Geo p → Geo p → Geo p} (hc : SurfaceData f d)
    (hex : ¬ Cylinder f ∨ Small S k) :
    ((triples (embed A) (embed B) (embed S) f).card : ℝ) ≤
      surfaceFactor d k M * (n:ℝ) * (n:ℝ)^ε * Real.sqrt n := by
  have hN := (card_pos.mpr ha.1).trans_eq hA
  have hN' : 1 ≤ (n:ℝ) := by exact_mod_cast hN
  have ht := Real.one_le_rpow hN' hε.le
  have hR : 0 ≤ planeFactor d k M * (n:ℝ)^ε * Real.sqrt n := by
    unfold planeFactor
    positivity
  have h₁ := difference_energy pc hM hN hp ha hA
  have h₂ := difference_energy pc hM hN hp hb hB
  apply (surface_bound ((embed_card _).le.trans hA.le) ((embed_card _).le.trans hB.le)
    ((embed_card _).le.trans hS.le) hR (plane_at norm proj pc hM hε hp ha hb hA hB)
    h₁ h₂ hc (hex.imp_right (fun hs => ⟨plane_at norm proj pc hM hε hp ha hs hA hS,
      plane_at norm proj pc hM hε hp hb hs hB hS⟩))).trans
  apply surface_scale hN' (by positivity) (by positivity) hM.le ht (by positivity)
  exact_mod_cast (show d*(d-1) ≤ d^2 by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))

def rationalTriples (A B S : Finset (ZMod p)) (F : Tri (Geo p)) :=
  (A ×ˢ B ×ˢ S).filter fun w => surface F (up p w.1) (up p w.2.1) (up p w.2.2) = 0

theorem rational_le (A B S : Finset (ZMod p)) (F : Tri (Geo p)) :
    (rationalTriples A B S F).card ≤
      (triples (embed A) (embed B) (embed S) (surface F)).card := by
  refine card_le_card_of_injOn
    (fun w => (up p w.1, up p w.2.1, up p w.2.2)) ?_ ?_
  · intro w hw
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    obtain ⟨hx,hyz⟩ := mem_product.mp hw
    obtain ⟨hy,hz⟩ := mem_product.mp hyz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hx,mem_product.mpr
      ⟨mem_image_of_mem _ hy,mem_image_of_mem _ hz⟩⟩,he⟩
  · intro w _ v _ he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext ((up p).injective he.1)
      (Prod.ext ((up p).injective he.2.1) ((up p).injective he.2.2))

end BeyondBox.StructuredEnergy
