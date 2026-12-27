module

public import BeyondBox.PlaneDeformation.Record

/-!
# One integral unit word for all osculation tests
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation

open PlaneEstimate ExpansionReduction MvPolynomial CurveValuation.Geometric

def bounds {E : ℕ} (v : Index → Fin (E+1)) (i : Index) := (v i).val

abbrev Targets (E : ℕ) := {v : Index → Fin (E+1) // 0 < bounds v 0 + bounds v 1}

abbrev Ticket (d E : ℕ) := Index × ∀ v : Targets E, ↥(flags d (bounds v.val))

variable {R : Type} [CommRing R] {d E p : ℕ} [Fact p.Prime]

def test (G : MvPolynomial Index R) (z : Index → R) :=
  eval₂Hom (Int.castRingHom R) (Sum.elim z G.coeff)

def stamp (G : MvPolynomial Index R) (z : Index → R) (w : Ticket d E) : R :=
  eval z (pderiv w.1 G) * ∏ v, test G z (flag (w.2 v).val)

theorem map_stamp {S : Type} [CommRing S] (f : R →+* S) (G : MvPolynomial Index R)
    (z : Index → R) (w : Ticket d E) :
    f (stamp G z w) = stamp (G.map f) (f ∘ z) w := by
  have ht (Q) : f (test G z Q) = test (G.map f) (f ∘ z) Q := by
    rw [test,test,map_eval₂Hom]
    apply eval₂Hom_congr (Subsingleton.elim _ _) _ rfl
    funext a
    cases a with
    | inl i => rfl
    | inr e => exact (coeff_map ..).symm
  rw [stamp,stamp,map_mul,map_prod,pderiv_map]
  simp only [ht]
  congr 1
  rw [eval₂_comp,← eval_map]

theorem ticket {G : MvPolynomial Index (ZMod p)} (h : G.totalDegree ≤ d)
    {z : Index → ZMod p} (hz : Regular E G z) :
    ∃ w : Ticket d E, stamp G z w ≠ 0 := by
  obtain ⟨i,hi⟩ := hz.2.1
  have h₀ : (G.map (up p)).totalDegree ≤ d := by
    unfold totalDegree at h ⊢
    exact (Finset.sup_mono (support_map_subset (up p) G)).trans h
  choose b hb h₁ using fun v : Targets E =>
    (criterion (G.map (up p)) (up p ∘ z) (bounds v.val) h₀).mp (hz.2.2 (bounds v.val) v.property (fun j =>
      Nat.le_of_lt_succ (v.val j).isLt))
  let w : Ticket d E := ⟨i,fun v => ⟨b v,hb v⟩⟩
  refine ⟨w,mul_ne_zero hi (prod_ne_zero_iff.mpr fun v _ hv => h₁ v ?_)⟩
  have e : up p (test G z (flag (b v))) =
      evalTest (G.map (up p)) (up p ∘ z) (flag (b v)) := by
    rw [test,evalTest,map_eval₂Hom]
    apply eval₂Hom_congr (Subsingleton.elim _ _) _ rfl
    funext a
    cases a with
    | inl i => rfl
    | inr a => exact (coeff_map ..).symm
  exact e.symm.trans ((congrArg (up p) hv).trans (map_zero _))

variable {D : Index → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

def valid (p E : ℕ) (q : Slots D d → ℤ) (x : (Σ i, D i) → ℤ) :=
  (p:ℤ) ∣ eval (affine q x) (poly q) ∧
    ∃ w : Ticket d E, ¬ p ∣ (stamp (poly q) (affine q x) w).natAbs

theorem accepts {a : Sparse.Maps D PlaneRows p} {s : Sparse.Values PlaneRows p}
    {G : MvPolynomial Index (ZMod p)} {q : Slots D d → ℤ}
    (hq : ∀ i, (q i:ZMod p) = record d a s G i) (hg : G.totalDegree ≤ d)
    (x : (Σ i, D i) → ℤ)
    (hx : Regular E G (coord (Sparse.observe a s (BaseCase.Layout.unflatten D x)))) :
    valid p E q x := by
  constructor
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change Int.castRingHom (ZMod p) (eval _ _) = 0
    rw [eval₂_comp,← eval_map,recorded a s G hq hg,output a s G hq]
    exact hx.1
  obtain ⟨w,hw⟩ := ticket hg hx
  refine ⟨w,fun he => hw ?_⟩
  have h : Int.castRingHom (ZMod p) (stamp (poly q) (affine q x) w) = 0 := by
    change ((stamp (poly q) (affine q x) w : ℤ):ZMod p) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.mpr he
  rwa [map_stamp,recorded a s G hq hg,output a s G hq] at h

end BeyondBox.PlaneDeformation
