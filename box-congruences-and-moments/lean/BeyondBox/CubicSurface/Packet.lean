module

public import BeyondBox.CubicSurface.Slope
public import BeyondBox.CubicFourier.Projections

/-!
# Placing the finite packet on the graph and identifying its target
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicSurface

open Icosahedron CubicHessian SquareAlgebra CubicFourier

def four {T : Type} (a : Quad T) : Fin 4 → T := ![a.1.1,a.1.2,a.2.1,a.2.2]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def shifts (b : Quad (Plane (p ^ 2))) (i : Fin 4) := red (four b i)

def normalize (c : ZMod (p ^ 2)) (y : Plane p) : Fin 2 → ZMod p :=
  ![-y.1 / reduce p c,-y.2 / reduce p c]

def scale (c : ZMod (p ^ 2)) (v : Fin 2 → ZMod p) : Plane p :=
  (-v 0 * reduce p c,-v 1 * reduce p c)

theorem scale_normalize {c : ZMod (p ^ 2)} (hc : reduce p c ≠ 0) (y : Plane p) :
    scale c (normalize c y) = y := by
  simp [scale,normalize,neg_div,div_mul_cancel₀ _ hc]

variable (ι : ZMod p →+* K)

private theorem slot (x : Plane (p ^ 2)) (v : ZMod (p ^ 2)) (h : v ∈ roots x) :
    R (ι (red x).1) (ι (red x).2) (ι (reduce p v)) = 0 ∧
      ι (red x).1 * J (ι (red x).1) (ι (red x).2) ≠ 0 := by
  obtain ⟨hx,hv⟩ := (roots_mem _ _).mp h
  have e : R (red x).1 (red x).2 (reduce p v) = 0 := by rw [red,← reduce_R,hv,map_zero]
  have d : (red x).1 * J (red x).1 (red x).2 ≠ 0 := by
    simpa only [valid,map_mul,reduce_J,red] using hx
  exact ⟨by simpa [R,map_ofNat] using congrArg ι e,
    by simpa [J,map_ofNat] using (map_ne_zero_iff ι ι.injective).mpr d⟩

private theorem pair_slope (x : Plane (p ^ 2)) (v : ZMod (p ^ 2)) :
    (formula (ZMod p)).pair ι (ι (red x).1) (ι (red x).2) (ι (reduce p v)) =
      (ι (CubicFourier.slope x v).1,ι (CubicFourier.slope x v).2) := by
  rw [pair_eq,slope_eq]
  simp [gradient,red,div_eq_mul_inv,Rd,Ru,Rv,R₁,R₂,map_ofNat]

private theorem translated_red (b : Quad (Plane (p ^ 2))) (x : Plane p) (i : Fin 4) :
    red (four (translated b x) i) = x + shifts b i := by
  have h (y : Plane (p ^ 2)) : red (baseLift x + y) = x + red y := by
    have e : red (baseLift x + y) = red (baseLift x) + red y := by simp [red]
    rw [e,red_baseLift]
  fin_cases i <;> exact h _

theorem packet_info (h2 : (2 : K) ≠ 0) (b : Quad (Plane (p ^ 2)))
    {c : ZMod (p ^ 2)} (hc : reduce p c ≠ 0) {s : Sheet p}
    (h : s ∈ (rootPacket b c).points) :
    ι ∘ coords s ∈ (system (shifts b)).locus ι ∧
    (system (shifts b)).target ι (ι ∘ coords s) =
      ι ∘ normalize c ((rootPacket b c).target s.1 s.2) := by
  obtain ⟨x,v⟩ := s
  let V (i : Fin 4) := ι (reduce p (four v i))
  let Y := translated b x
  have eq : ι ∘ coords (⟨x,v⟩ : Sheet p) = point (ι x.1) (ι x.2) V := by
    funext i
    fin_cases i <;> rfl
  have hv (i : Fin 4) : four v i ∈ roots (four Y i) := by
    simp only [Packet.points,rootPacket,mem_sigma,mem_univ,true_and,mem_product] at h
    fin_cases i
    · exact h.1.1
    · exact h.1.2
    · exact h.2.1
    · exact h.2.2
  rw [eq]
  constructor
  · apply on_sheet ι _ _ _ _ h2
    intro i
    have e := slot ι _ _ (hv i)
    unfold Y at e
    rw [translated_red,Prod.fst_add,Prod.snd_add,map_add,map_add] at e
    exact e
  · have he (i : Fin 4) :
        (formula (ZMod p)).pair ι (ι x.1 + ι (shifts b i).1)
          (ι x.2 + ι (shifts b i).2) (V i) =
        (ι (CubicFourier.slope (four Y i) (four v i)).1,
         ι (CubicFourier.slope (four Y i) (four v i)).2) := by
      have e := pair_slope ι (four (translated b x) i) (four v i)
      rw [translated_red,Prod.fst_add,Prod.snd_add,map_add,map_add] at e
      exact e
    rw [Chart.target,output_eq]
    funext i
    fin_cases i <;>
      simp [combine,he,normalize,rootPacket,neg_div,mul_div_cancel_right₀ _ hc,Y,four]

end BeyondBox.CubicSurface
