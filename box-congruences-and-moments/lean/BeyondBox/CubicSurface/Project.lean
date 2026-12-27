module

public import BeyondBox.CubicSurface.Extract
public import BeyondBox.CubicSurface.Packet

/-!
# From the two eliminations to the projection data for stationary phase
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicSurface

open CubicFourier SquareAlgebra

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : ZMod p →+* K}
    {b : Quad (Plane (p ^ 2))} {c : ZMod (p ^ 2)} {B l : ℕ}

private theorem fibre_relations (h2 : (2 : K) ≠ 0) (hc : reduce p c ≠ 0) {y : Plane p}
    (eqs : ∀ j : Fin l → Fin 6, EquationOn (system (shifts b)) ι B (normalize c y) j)
    {s : Finset (Sheet p)} (hs : ∀ z ∈ s, z ∈ (rootPacket b c).points ∧
      (rootPacket b c).target z.1 z.2 = y) :
    Grid.Relations (s.image coords) l B := by
  intro j
  obtain ⟨P,hP,hb,he⟩ := eqs j
  refine ⟨P,hP,hb,?_⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  obtain ⟨hp,hy⟩ := hs w hw
  obtain ⟨hx,hm⟩ := packet_info ι h2 b hc hp
  exact he _ hx (by rw [hm,hy])

def allowance (B : ℕ) := (B+1)^6 + 6 * B^2

/-- Each exceptional entry is an entire fibre, possibly empty or reducible.
Its pairwise projection equations suffice for the grid estimate. -/
theorem projections (h2 : (2 : K) ≠ 0) (hc : reduce p c ≠ 0)
    (bez : PlaneBezout) (ir : (system (shifts b)).irreducible ι)
    (dom : Dominant ι ((system (shifts b)).locus ι)
      (fun x => (system (shifts b)).target ι x))
    (pr : (system (shifts b)).projected ι B) :
    Nonempty (Projections (rootPacket b c) (allowance B)) := by
  let P := rootPacket b c
  obtain ⟨E,hE,he⟩ := finite_fibres bez ir dom pr
  have hd : E.card ≤ allowance B := hE.trans (Nat.le_add_left _ _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card E ≤ Fintype.card (Fin (allowance B)) by simpa using hd)
  let value := Function.extend e (fun u : E => scale c u.val) (fun _ => (0 : Plane p))
  let T := univ.image e
  let locus (i : Fin (allowance B)) := P.points.filter fun z => P.target z.1 z.2 = value i
  refine ⟨⟨B,Nat.le_add_right _ _,T,locus,value,?_,?_,?_,?_⟩⟩
  · exact fun _ _ => filter_subset _ _
  · exact fun _ _ _ hz => (mem_filter.mp hz).2
  · intro i _
    exact fibre_relations h2 hc (fun j => curve ir dom pr (normalize c (value i)) j)
      (fun _ hz => mem_filter.mp hz)
  · intro y
    by_cases h : normalize c y ∈ E
    · let u : E := ⟨normalize c y,h⟩
      have hi : e u ∈ T := mem_image_of_mem e (mem_univ _)
      have hy : value (e u) = y :=
        (e.injective.extend_apply _ _ u).trans (scale_normalize hc y)
      intro j
      refine ⟨1,one_ne_zero,by simp,?_⟩
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hp,hn⟩ := mem_sdiff.mp hx
      exact (hn (mem_biUnion.mpr ⟨e u,hi,by unfold locus; rw [hy]; exact hp⟩)).elim
    · exact fibre_relations h2 hc (he _ h) (fun _ hz => mem_filter.mp (mem_sdiff.mp hz).1)

end BeyondBox.CubicSurface
