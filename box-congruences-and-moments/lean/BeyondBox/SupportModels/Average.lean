module

public import BeyondBox.SupportModels.Generic

/-!
# Averaging heights over a finite cover
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

section Averaging

namespace Mean

variable {e : ℕ} [NeZero e] {f g : Fin e → ℝ} {C : ℝ}

def avg (f : Fin e → ℝ) := ∑ i, ((e:ℝ)⁻¹ * f i)

theorem total : ∑ _i : Fin e, (e:ℝ)⁻¹ = 1 := by
  simp [NeZero.ne e]

omit [NeZero e] in
theorem mono (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by positivity)

omit [NeZero e] in
theorem add (f g : Fin e → ℝ) : avg (fun i => f i + g i) = avg f + avg g := by
  simp only [avg,mul_add,sum_add_distrib]

omit [NeZero e] in
theorem mul (t : ℝ) (f : Fin e → ℝ) : avg (fun i => t * f i) = t * avg f := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem constant (C : ℝ) : avg (fun _ : Fin e => C) = C := by
  rw [avg,← sum_mul,total,one_mul]

omit [NeZero e] in
theorem perm (f : Fin e → ℝ) (τ : Equiv.Perm (Fin e)) : avg (f ∘ τ) = avg f :=
  Equiv.sum_comp τ (fun i => (e:ℝ)⁻¹ * f i)

theorem upper (h : ∀ i, f i ≤ C) : avg f ≤ C :=
  (mono h).trans_eq (constant C)

theorem lower (h : ∀ i, C ≤ f i) : C ≤ avg f :=
  (constant (e := e) C).symm.trans_le (mono h)

theorem bounded (h : ∀ i, |f i| ≤ C) : |avg f| ≤ C :=
  abs_le.mpr ⟨lower fun i => (abs_le.mp (h i)).1,upper fun i => (abs_le.mp (h i)).2⟩

theorem compare (τ : Equiv.Perm (Fin e)) (h : ∀ i, |f i - g (τ i)| ≤ C) :
    avg f ≤ avg g + C ∧ avg g ≤ avg f + C := by
  rw [← perm g τ]
  constructor
  · have h' := mono (f := f) (g := fun i => (g ∘ τ) i + C)
      (fun i => sub_le_iff_le_add'.mp (abs_le.mp (h i)).2)
    simpa only [add,constant] using h'
  have h' : ∀ i, (g ∘ τ) i ≤ f i + C := fun i => by
    have ha := (abs_le.mp (h i)).1
    change g (τ i) ≤ f i + C
    linarith only [ha]
  simpa only [add,constant] using mono h'

open BeyondBox.Height

variable {Ω : Type*} {l : Filter Ω} {F G : Ω → Fin e → ℝ}

theorem same (h : ∃ C : ℝ, ∀ᶠ z in l, ∃ τ : Equiv.Perm (Fin e),
    ∀ i, |F z i - G z (τ i)| ≤ C) : Same l (fun z => avg (F z)) (fun z => avg (G z)) := by
  obtain ⟨C,h⟩ := h
  constructor
  · exact ⟨C,h.mono fun _ hz => (compare hz.choose hz.choose_spec).1⟩
  exact ⟨C,h.mono fun _ hz => (compare hz.choose hz.choose_spec).2⟩

theorem equal (h : ∃ C : ℝ, ∀ᶠ z in l, ∀ i, |F z i - G z i| ≤ C) :
    Same l (fun z => avg (F z)) (fun z => avg (G z)) := by
  obtain ⟨C,h⟩ := h
  exact same ⟨C,h.mono fun _ hz => ⟨Equiv.refl _,hz⟩⟩

end Mean

end Averaging

section Domain

variable {I κ : Type*} [Fintype I] [Fintype κ] {S : Scale} {V : Fibre S I} {r : ℕ}
  {B : Base V} {G : B.Chart r κ} {O : G.Y.datum.Point → Prop} {pairs : FixedPair → Prop}

variable (G)

/-- Generic arithmetic points on the inverse chart. -/
def ordinary : Filter G.Point where
  sets := {s | ∃ a : G.M.R, a ≠ 0 ∧ ∀ z : G.Point, z.f.val a ≠ 0 → z ∈ s}
  univ_sets := ⟨1,one_ne_zero,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨a,ha,h⟩ hst
    exact ⟨a,ha,fun z hz => hst (h z hz)⟩
  inter_sets := by
    rintro s t ⟨a,ha,h⟩ ⟨b,hb,k⟩
    refine ⟨a*b,mul_ne_zero ha hb,fun z hz => ?_⟩
    rw [map_mul,mul_ne_zero_iff] at hz
    exact ⟨h z hz.1,k z hz.2⟩

def world (z : G.Point) := Metrics.total (Families.put B.D.E.P z.b z.x z.c)

variable {G} (A : G.Lifts O) (bound : Site A.Q → Prop)

def here (z : Sampling.Space A) := G.specialize A (Sampling.view A z)

theorem ordinary_lift : Tendsto (here A) (Sampling.along A bound) (ordinary G) := by
  rintro s ⟨a,ha,hu⟩
  change ∀ᶠ z in Sampling.along A bound, here A z ∈ s
  filter_upwards [Sampling.avoids A bound ha] with z hz
  exact hu _ hz

theorem world_le (hb : ∀ z, bound z → HasSize (S.N z.i) 2 z.x z.c) :
    ∃ C : ℝ, ∀ᶠ z in Sampling.along A bound,
      world G (here A z) ≤ C * Real.log (S.N (Sampling.idx A z)) := by
  refine ⟨B.D.E.P.weight r 2 I κ,?_⟩
  filter_upwards [Sampling.valid A bound,(Sampling.large A bound).eventually
    (B.D.E.P.bound (ι := I) (κ := κ) r 2)] with z hz hi
  exact hi _ _ (hb _ hz)

open BeyondBox.Height

theorem growth {e : ℕ} [NeZero e] {H : G.Point → Fin e → ℝ}
    (hb : ∀ z, bound z → HasSize (S.N z.i) 2 z.x z.c)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in ordinary G, ∀ i, |H z i| ≤ C * (world G z + 1)) :
    Moderate (Sampling.along A bound) (fun z => Real.log (S.N (Sampling.idx A z)))
      (fun z => Mean.avg (H (here A z))) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD⟩ := world_le A bound hb
  have hl : Tendsto (fun i => Real.log (S.N i)) (U : Filter ℕ) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr S.eventually))
  refine ⟨C * (D + 1),?_⟩
  filter_upwards [(ordinary_lift A bound).eventually h,hD,
    (hl.comp (Sampling.large A bound)).eventually (eventually_ge_atTop 1)] with z hz hd ht
  refine (Mean.bounded hz).trans ?_
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hd ht) hC

end Domain

end BeyondBox.SupportModels
