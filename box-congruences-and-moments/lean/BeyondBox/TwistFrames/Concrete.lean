module

public import BeyondBox.TwistFrames.Assignments

/-!
# Concrete finite rows of primitive signed representatives
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

open BeyondBox.TwistEuler

variable {n : ℕ} {A B : ℤ} {J : Finset (Fin (n+1))} (D : Colors A B J)

namespace Colors

variable (q : P n D.bad) (η U : ℝ) (K : ℕ)

def vectors : Finset Vec :=
  let s := Icc (-⌊U/η⌋) ⌊U/η⌋
  (s ×ˢ s).filter fun v =>
    RealBox A B η U v ∧ (m q)^2 ∣ (Q A B v).natAbs ∧
    D.assignment (m q) (tag A B (m q) v) = q

theorem vector_mem (v : Vec) :
    v ∈ D.vectors q η U ↔ RealBox A B η U v ∧ (m q)^2 ∣ (Q A B v).natAbs ∧
    D.assignment (m q) (tag A B (m q) v) = q := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  have ht (a : ℤ) (ha : |(a:ℝ)| ≤ U/η) : a ∈ Icc (-⌊U/η⌋) ⌊U/η⌋ := by
    have h₁ : -a ≤ ⌊U/η⌋ := Int.le_floor.mpr (by rw [Int.cast_neg]; linarith [(abs_le.mp ha).1])
    exact mem_Icc.mpr ⟨by omega,Int.le_floor.mpr (abs_le.mp ha).2⟩
  exact mem_product.mpr ⟨ht _ ((le_max_left ..).trans h.1.2.2.2), ht _ ((le_max_right ..).trans h.1.2.2.2)⟩

theorem vector_positive {v : Vec} (h : v ∈ D.vectors q η U) : 0 < Q A B v := by
  have he := ((D.vector_mem q η U v).mp h).1.2.1
  exact_mod_cast lt_of_le_of_lt (by positivity : 0 ≤ η^2*U^4) he

def twist (A B : ℤ) (v : Vec) : ℕ := (Q A B v).natAbs / (sq A B v)^2

theorem twist_spec {v : Vec} (h : 0 < Q A B v) :
    Squarefree (twist A B v) ∧ (Q A B v).natAbs = twist A B v * sq A B v^2 := by
  obtain ⟨hp,d,hd,he⟩ := sq_spec h
  have he' : (Q A B v).natAbs = d * sq A B v^2 := by
    have he'' := (Int.eq_natAbs_of_nonneg h.le).symm.trans he
    exact_mod_cast he''
  unfold twist
  rw [he', Nat.mul_div_cancel _ (pow_pos hp _)]
  exact ⟨hd,rfl⟩

def row : Row Vec (m q) where
  vectors := D.vectors q η U
  q := fun v => (Q A B v).natAbs
  free := twist A B
  sq := sq A B
  hpos := m_pos q
  pos := fun _ h => (sq_spec (D.vector_positive q η U h)).1
  sf := fun _ h => (twist_spec (D.vector_positive q η U h)).1
  split := fun _ h => (twist_spec (D.vector_positive q η U h)).2
  bound := max K ((D.vectors q η U).sup (sq A B))
  large := fun _ h => (le_sup (f := sq A B) h).trans (le_max_right ..)

def table : Roots (D.row q η U K) Root where
  roots := D.lift q
  tag := fun k => tag A B (m q*k)
  valid := by
    intro k hk v hv hd
    obtain ⟨hb,_,ha⟩ := (D.vector_mem q η U v).mp hv
    obtain ⟨hr,hs⟩ := tag_spec hb.1 (mul_pos (m_pos q) hk) hd
    apply (D.lift_mem hr).mpr
    rw [← tag_eq hb.1 (down_root (dvd_mul_right ..) hr) (span_down (dvd_mul_right ..) hr hs)]
    exact ha

def sectionSet (k : ℕ) (r : Root) :=
  ((D.vectors q η U).filter fun v => (m q*k)^2 ∣ (Q A B v).natAbs).filter
    fun v => tag A B (m q*k) v = r

theorem section_mem {k : ℕ} {r : Root} (hr : r ∈ D.lift q k) (v : Vec) :
    v ∈ D.sectionSet q η U k r ↔ RealBox A B η U v ∧ Span (m q*k) r v := by
  have hs := D.lift_spec hr
  rw [sectionSet,mem_filter,mem_filter,D.vector_mem]
  constructor
  · rintro ⟨⟨⟨hb,_⟩,hd⟩,he⟩
    exact ⟨hb,he ▸ (tag_spec hb.1 hs.1 hd).2⟩
  · rintro ⟨hb,hv⟩
    have hd := dvd_mul_right (m q) k
    have ht := tag_eq hb.1 (down_root hd hs) (span_down hd hs hv)
    refine ⟨⟨⟨hb,span_square (down_root hd hs) (span_down hd hs hv),?_⟩,
      span_square hs hv⟩,tag_eq hb.1 hs hv⟩
    rw [ht]
    exact (D.lift_mem hs).mp hr

end Colors

end BeyondBox.TwistFrames
