module

public import BeyondBox.Geometry.Average
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A finite-index packing estimate without Voronoi cells

A short real basis drawn from the observed differences gives a rounding
procedure in their integer span. The rounded lift of a residue need only
preserve its coset. Recording the displacement in that coset recovers the
rank loss even when distinct basis vectors coincide after reduction.
-/

@[expose] public section

noncomputable section

open Finset Module MeasureTheory Metric

namespace BeyondBox.Lattice

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup W] {L : Submodule ℤ E}

/-- Rounding uses the integer span of the short vectors, which may be a
proper sublattice of the given group. -/
theorem rounding {D : Set E} (hD : Submodule.span ℝ D = ⊤)
    {R : ℝ} (hR : ∀ y ∈ D, ‖y‖ ≤ R) (x : E) :
    ∃ z ∈ Submodule.span ℤ D, ‖x - z‖ ≤ finrank ℝ E * R := by
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent ℝ D
  let : Fintype s := hli.setFinite.fintype
  let b := Basis.mk hli (by rw [Subtype.range_coe, hspan, hD])
  have hb : Set.range b ⊆ D := by
    rintro _ ⟨i, rfl⟩
    simpa only [b, Basis.mk_apply] using hs i.property
  refine ⟨ZSpan.floor b x, Submodule.span_mono hb (ZSpan.floor b x).property, ?_⟩
  refine (ZSpan.norm_fract_le b x).trans ?_
  rw [finrank_eq_card_basis b]
  simpa using (sum_le_sum (s := univ) fun i _ => hR (b i) (hb (Set.mem_range_self i)))

theorem representative (a : L →+ W) (T : AddSubgroup W) {X : Finset L}
    (hX : Submodule.span ℝ ((fun v : L => (v : E)) '' (X : Set L)) = ⊤)
    (ha : ∀ v ∈ X, a v ∈ T) {R : ℝ} (hR : ∀ v ∈ X, ‖(v : E)‖ ≤ R)
    (x : E) (w : a.range) :
    ∃ u : L, a u - (w : W) ∈ T ∧ ‖(u : E) + x‖ ≤ finrank ℝ E * R := by
  obtain ⟨v, hv⟩ := w.property
  obtain ⟨z, hz, hb⟩ := rounding hX (R := R)
    (by rintro _ ⟨y, hy, rfl⟩; exact hR y hy) ((v : E) + x)
  let G := (T.comap a).map L.toAddSubgroup.subtype
  have hle : Submodule.span ℤ ((fun v : L => (v : E)) '' (X : Set L)) ≤
      AddSubgroup.toIntSubmodule G := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, ha y hy, rfl⟩
  have hgz : z ∈ G := hle hz
  obtain ⟨u, hu, rfl⟩ := hgz
  refine ⟨v-u, ?_, ?_⟩
  · rw [map_sub, hv, sub_right_comm, sub_self, zero_sub]
    exact T.neg_mem hu
  · rw [Submodule.coe_sub, sub_add_eq_add_sub]
    exact hb

/-- Interpolation between the ordinary injection and the coset injection. -/
theorem interpolate {A B U V t : ℝ} (hA : 0 ≤ A) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (h : A ≤ B) (h' : A * U ≤ B * V) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    A * U^t ≤ B * V^t := by
  have he (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      x ^ (1 - t) * (x*y)^t = x * y^t := by
    rw [Real.mul_rpow hx hy, ← mul_assoc, ← Real.rpow_add' hx (by linarith :
      1 - t + t ≠ 0), sub_add_cancel, Real.rpow_one]
  rw [← he _ _ hA hU, ← he _ _ (hA.trans h) hV]
  exact mul_le_mul (Real.rpow_le_rpow hA h (sub_nonneg.mpr ht'))
    (Real.rpow_le_rpow (mul_nonneg hA hU) h' ht) (by positivity)
    (Real.rpow_nonneg (hA.trans h) _)

variable [Finite W]

/-- An additive subgroup of a prime-field vector space is a linear subspace.
This normalization uses its cardinality, so the proof also works for finite
abelian target groups with no distinguished field. -/
def charge (T : AddSubgroup W) (t : ℝ) : ℝ := (Nat.card T : ℝ)^t

theorem charge_pos (T : AddSubgroup W) (t : ℝ) : 0 < charge T t :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr Nat.card_pos) _

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem record_coset (a : L →+ W) (T : AddSubgroup W) (X : Finset L)
    (ha : ∀ v ∈ X, a v ∈ T) (u : a.range → L)
    (hu : ∀ w, a (u w) - (w : W) ∈ T)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ Y : Finset L, (∀ y ∈ Y, ∃ v ∈ X, ∃ w, y = v + u w) ∧
      (X.card : ℝ) * charge a.range t ≤ (Y.card : ℝ) * charge T t := by
  classical
  let := Fintype.ofFinite a.range
  let := Fintype.ofFinite T
  let F (z : L × a.range) := z.1 + u z.2
  let Y := (X ×ˢ univ).image F
  have hl : X.card ≤ Y.card := by
    refine card_le_card_of_injOn (fun v => v + u 0) ?_
      (fun _ _ _ _ h => add_right_cancel h)
    exact fun v hv => mem_image.mpr ⟨(v, 0), mem_product.mpr ⟨hv, mem_univ _⟩, rfl⟩
  let S := (univ : Finset T).image (fun y : T => (y : W))
  have hS : S.card = Nat.card T := by
    unfold S
    rw [card_image_of_injective _ Subtype.val_injective, card_univ, Nat.card_eq_fintype_card]
  have hh : (X ×ˢ (univ : Finset a.range)).card ≤ (Y ×ˢ S).card := by
    apply card_le_card_of_injOn (fun z => (F z, a (F z) - (z.2 : W)))
    · rintro ⟨v, w⟩ hv
      refine mem_product.mpr ⟨mem_image_of_mem _ hv, ?_⟩
      have h : a (v + u w) - (w : W) ∈ T := by
        rw [map_add, add_sub_assoc]
        exact T.add_mem (ha _ (mem_product.mp hv).1) (hu w)
      exact mem_image.mpr ⟨⟨_, h⟩, mem_univ _, rfl⟩
    · rintro ⟨v, w⟩ _ ⟨v', w'⟩ _ he
      obtain ⟨he, hsub⟩ := Prod.mk.inj he
      rw [he] at hsub
      have hw : w = w' := Subtype.ext (sub_right_inj.mp hsub)
      subst w'
      exact Prod.ext (add_right_cancel he) rfl
  rw [card_product, card_univ, ← Nat.card_eq_fintype_card, card_product, hS] at hh
  refine ⟨Y, ?_, interpolate (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hl) (by exact_mod_cast hh) ht ht'⟩
  intro y hy
  obtain ⟨⟨v, w⟩, h, rfl⟩ := mem_image.mp hy
  exact ⟨v, (mem_product.mp h).1, w, rfl⟩

variable [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L] [IsZLattice ℝ L]

/-- The converse packing step of Lemma 2.2. We retain multiplicity in the
image and use only the actual image of the whole ambient lattice. -/
theorem packing (μ : Measure E) [μ.IsAddHaarMeasure]
    (a : L →+ W) (T : AddSubgroup W) (X : Finset L)
    (hX : Submodule.span ℝ ((fun v : L => (v : E)) '' (X : Set L)) = ⊤)
    (ha : ∀ v ∈ X, a v ∈ T) {R : ℝ} (hR : ∀ v ∈ X, ‖(v : E)‖ ≤ R)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ((X.card : ℝ) * charge a.range t / charge T t) * ZLattice.covolume L μ ≤
      μ.real (closedBall 0 (R + finrank ℝ E * R)) := by
  apply le_measure_of_le_card μ L measurableSet_closedBall measure_closedBall_lt_top.ne
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (charge_pos _ _).le) (charge_pos _ _).le)
  intro x
  choose u hu hb using representative a T hX ha hR x
  obtain ⟨Y, hy, hc⟩ := record_coset a T X ha u hu ht ht'
  refine ⟨Y, ?_, (div_le_iff₀ (charge_pos _ _)).mpr hc⟩
  intro y h
  obtain ⟨v, hv, w, rfl⟩ := hy y h
  rw [mem_closedBall, dist_zero_right, Submodule.coe_add, add_assoc]
  exact (norm_add_le _ _).trans (add_le_add (hR v hv) (hb w))

end BeyondBox.Lattice
