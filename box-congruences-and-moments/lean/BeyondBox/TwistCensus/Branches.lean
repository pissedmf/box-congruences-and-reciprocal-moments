module

public import BeyondBox.TwistCensus.Degrees
public import BeyondBox.TwistCensus.Lift

/-!
# Good-prime colors indexed by the actual factor count
-/

@[expose] public section

noncomputable section

open Real Finset Filter BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames BeyondBox.TwistRootBounds
open scoped Classical

namespace BeyondBox.TwistCensus

namespace Branch

abbrev Palette (A B : ℤ) := Fin (factorCount A B + 1)

/-- The linear factors including infinity. Any nonlinear remainder has
just one label, since the affine polynomial has degree three. -/
def index (A B : ℤ) : I A B ↪ Palette A B :=
  (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by rw [count]; exact branchCount_le A B))

def J (A B : ℤ) := univ.image (index A B)

lemma J_card (A B : ℤ) : (J A B).card = branchCount A B := by
  rw [J, card_image_of_injective _ (index A B).injective, card_univ, count]

def extra (A B : ℤ) : Palette A B :=
  if h : ∃ i, i ∉ J A B then h.choose else 0

def paint (A B : ℤ) (p : ℕ) (r : Root) : Palette A B :=
  if h : ∃ i : I A B, residue p i = r then index A B h.choose else extra A B

variable {A B : ℤ} {p : ℕ} {r : Root}

lemma extra_case (h : extra A B ∈ J A B) (hd : 4*A^3+27*B^2 ≠ 0) :
    branchCount A B = 4 := by
  have he : J A B = univ := by
    apply eq_univ_of_forall
    intro i
    by_contra hi
    have hh : ∃ i, i ∉ J A B := ⟨i,hi⟩
    rw [extra,dite_eq_left hh] at h
    exact hh.choose_spec h
  have hc := congrArg Finset.card he
  rw [J_card,card_univ,Fintype.card_fin] at hc
  rcases factor_cases hd with h' | h'
  · exact h'.2
  · omega

lemma all_linear (hd : 4*A^3+27*B^2 ≠ 0) (hp : p.Prime) (hu : p ∉ bad A B)
    (h : extra A B ∈ J A B) (hr : IsRoot A B p r) :
    ∃ i : I A B, residue p i = r := by
  let S := (univ : Finset (I A B)).image (residue p)
  have hs : S ⊆ rootSet A B p := by
    intro u he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact root_mem.mpr (residue_spec hp.pos i).1
  have hc : S.card = 4 := by
    unfold S
    rw [card_image_of_injective _ (injective hp hu),
      card_univ, count, extra_case h hd]
  have hh : S = rootSet A B p := eq_of_subset_of_card_le hs (by
    rw [size hd hp hu, hc]
    have := field_card A B hp
    omega)
  have hm : r ∈ S := hh.symm ▸ root_mem.mpr hr
  obtain ⟨i,_,he⟩ := mem_image.mp hm
  exact ⟨i,he⟩

lemma paint_iff (hd : 4*A^3+27*B^2 ≠ 0) (hp : p.Prime)
    (hu : p ∉ bad A B) (hr : IsRoot A B p r) (i : I A B) :
    paint A B p r = index A B i ↔ r = residue p i := by
  unfold paint
  split
  next h =>
    rw [(index A B).injective.eq_iff]
    exact ⟨fun he => he ▸ h.choose_spec.symm,
      fun he => injective hp hu (h.choose_spec.trans he)⟩
  next h =>
    refine ⟨fun he => ?_,fun he => (h ⟨i,he.symm⟩).elim⟩
    have hm : extra A B ∈ J A B := by rw [he]; exact mem_image_of_mem _ (mem_univ i)
    exact (h (all_linear hd hp hu hm hr)).elim

/-- Actual labels on every prime-power root. Integral linear forms are
the determinants against the corresponding rational branch vectors. -/
def colors (hd : 4*A^3+27*B^2 ≠ 0) : Colors A B (J A B) where
  bad := bad A B
  good := fun _ hp hu => good hd hp hu
  color := paint A B
  linear := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    refine ⟨(vec i).2, -(vec i).1, ?_⟩
    intro v hv hq
    rw [show (vec i).2 * v.1 + -(vec i).1 * v.2 = cross v (vec i) by unfold cross; ring]
    refine ⟨nonzero i hv hq, ?_⟩
    intro p hp hu k hk r hr hc hs
    have he := (paint_iff hd hp hu (down_root (dvd_pow_self _ hk.ne') hr) i).mp hc
    exact divides hd hp hu hk hr he hs

theorem linear_count (hd : 4*A^3+27*B^2 ≠ 0) (hp : p.Prime)
    (hu : p ∉ (colors hd).bad) (a : Palette A B) (ha : a ∈ J A B) :
    (colors hd).r p a = 1 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  have he : (rootSet A B p).filter (fun r => paint A B p r = index A B i) =
      {residue p i} := by
    ext r
    rw [mem_filter, root_mem, mem_singleton]
    exact ⟨fun h => (paint_iff hd hp hu h.1 i).mp h.2, fun h => by
      subst r
      have hr := (residue_spec hp.pos i).1
      exact ⟨hr,(paint_iff hd hp hu hr i).mpr rfl⟩⟩
  exact (congrArg Finset.card he).trans (card_singleton _)

theorem root_sum (hd : 4*A^3+27*B^2 ≠ 0) (hp : p.Prime)
    (hu : p ∉ (colors hd).bad) :
    ∑ i, (colors hd).r p i = 1 + (roots A B p).card :=
  ((colors hd).total _).trans (size hd hp hu)

end Branch

end BeyondBox.TwistCensus
