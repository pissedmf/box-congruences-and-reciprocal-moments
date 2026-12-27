module

public import BeyondBox.CrossExceptional.Dyadic
public import BeyondBox.CrossExceptional.Fibres
public import BeyondBox.CrossSmall.Main

/-!
# Exceptional common-prime groups above the transition
-/

@[expose] public section

noncomputable section

open Finset Filter Real BeyondBox.CrossBase BeyondBox.TwistAsymptotic
open scoped Classical

namespace BeyondBox.CrossExceptional


variable {A B : ℤ} {K L : ℝ} {P : ℕ} {s : Scale}

def family (D : Budget A B K P s.t L) (hK : 1 ≤ K) (hP : 0 < P)
    (i : GroupIndex) : ExceptionalGroup Entry (s.t^62 * scale s i ^ 2) s.R s.W (scale s i) where
  G := factors s P (scale s i)
  vectors := vectors A B P s (scale s i)
  fibre := fibre A B K P s (scale s i) i.1
  A := L^4
  nonneg := by positivity
  range := factors_card D
  harmonic := factors_harmonic D (scale_one s i) (scale_le s i)
  radical g hg := by
    have hg' : 0 < g := (mem_Icc.mp hg).1
    exact vector_cost D hP (scale_one s i) (scale_le s i) hg' _ fun _ hv =>
      (mem_vectors D hP (scale_one s i) (scale_le s i) hg').mp hv
  simultaneous g hg v hv := by
    have hg' : 0 < g := (mem_Icc.mp hg).1
    exact fibre_card D hK (scale_one s i) (scale_le s i)
      ((mem_vectors D hP (scale_one s i) (scale_le s i) hg').mp hv) i.1

theorem cover (D : Budget A B K P s.t L) (hK : 1 ≤ K) (hP : 0 < P)
    {y : Entry} (hy : Valid A B K P s y) (he : Exceptional s y) :
    y ∈ (bins s).biUnion fun i => (family D hK hP i).tests := by
  obtain ⟨p,hp,hu,hjoint⟩ := he
  obtain ⟨i,hi,hi',hm,hm'⟩ := bin_mem hy.1 hp hu
  obtain ⟨hc,hr⟩ := hy.2.joint p hp hu hjoint
  obtain ⟨w,g,v,m,h⟩ := CrossSmall.extract hP D.threshold hy.1 hp
    (Nat.coprime_mul_iff_right.mp hc).2 hu hm hm' hr
  have hv := (mem_vectors D hP (scale_one s i) (scale_le s i) h.gpos (v := v)).mpr
    ⟨y.1,p,w,m,hy.1,h⟩
  refine mem_biUnion.mpr ⟨i,hi,?_⟩
  rw [ExceptionalGroup.tests]
  let _ : DecidableEq Entry := fun a b => Classical.propDecidable (a = b)
  refine mem_biUnion.mpr ⟨g,witness_factor (scale_one s i) h,mem_biUnion.mpr ⟨v,hv,?_⟩⟩
  change y ∈ fibre A B K P s (scale s i) i.1 g v
  rw [hi']
  exact fibre_mem hy hm hjoint.2 h

theorem groups_eventually (hd : 4*A^3+27*B^2 ≠ 0) (M : TwistLong.Presentation A B)
    (v : OAI.NumberTheory.Vojta.TruncatedHeightInequality) (hK : 1 ≤ K) (hP : 0 < P) :
    ∀ᶠ t : ℝ in atTop, ∀ s : Scale, s.t = t → ∀ S : Finset Entry,
      (∀ y ∈ S, Valid A B K P s y) → Nonempty (Groups s S) := by
  filter_upwards [budget_eventually hd M v K hP] with t D
  intro s ht S hS
  subst t
  exact ⟨⟨bins s,scale s,family D hK hP,fun i _ =>
    ⟨zero_lt_one.trans_le (scale_one s i),scale_le s i⟩,
    bin_weight D,fun y hy => cover D hK hP (hS y hy)⟩⟩

end BeyondBox.CrossExceptional
