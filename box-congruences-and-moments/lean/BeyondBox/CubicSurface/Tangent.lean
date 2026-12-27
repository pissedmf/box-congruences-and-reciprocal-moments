module

public import BeyondBox.CubicSurface.Form

/-!
# Independent tangent images on the simultaneous four-sheet cover
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicSurface

open Icosahedron SquareAlgebra CubicHessian

variable {k K : Type} [Field k] [Field K] (ι : k →+* K)

def shifted (b : Fin 4 → k × k) (i : Fin 4) := (ι (b i).1, ι (b i).2)

private theorem add_const (d x : K) (a : k) :
    jet d x + Chart.infinitesimal ι a = jet (d + ι a) x := by
  apply TrivSqZeroExt.ext <;> simp [Chart.infinitesimal]

private theorem witness (b : Fin 4 → k × k) (h2 : (2 : K) ≠ 0) (d u : K) (v : Fin 4 → K)
    (h : ∀ i, R (d + ι (b i).1) (u + ι (b i).2) (v i) = 0 ∧
      (d + ι (b i).1) * J (d + ι (b i).1) (u + ι (b i).2) ≠ 0)
    (x y : K) :
    ∃ a : Base 4 (DualNumber K), (∀ i, (a i).fst = point d u v i) ∧
      (system b).roots (Chart.infinitesimal ι) a ∧
      let H := signedHessian d u (shifted ι b) v
      let w := (system b).output (Chart.infinitesimal ι) a
      w.1.snd = H.1*x + H.2.1*y ∧ w.2.snd = H.2.1*x + H.2.2*y := by
  let D := fun i => d + ι (b i).1
  let U := fun i => u + ι (b i).2
  let g := fun i => gradient (D i) (U i) (v i)
  let w := fun i => jet (v i) ((g i).1 * x + (g i).2 * y)
  let H := fun i => hessian (D i) (U i) (v i)
  have e (i) := tangent_sheet (D i) (U i) (v i) x y (h i).1
    (R_simple _ _ _ h2 (h i).2 (h i).1)
  refine ⟨point (jet d x) (jet u y) w,?_,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
    · exact fst_jet _ _
    · exact fst_jet _ _
    · exact fst_jet _ _
  · intro i
    change (formula k).cubic (Chart.infinitesimal ι) (jet d x + Chart.infinitesimal ι (b i).1)
      (jet u y + Chart.infinitesimal ι (b i).2) (w i) = 0
    rw [cubic_eq,add_const,add_const]
    exact (e i).1
  · have hp (i) :
        (formula k).pair (Chart.infinitesimal ι)
          (jet d x + Chart.infinitesimal ι (b i).1)
          (jet u y + Chart.infinitesimal ι (b i).2) (w i) =
        (jet (g i).1 ((H i).1*x + (H i).2.1*y),jet (g i).2 ((H i).2.1*x + (H i).2.2*y)) := by
      rw [add_const,add_const,pair_eq]
      exact (e i).2
    change ((system b).output (Chart.infinitesimal ι) (point (jet d x) (jet u y) w)).1.snd = (combine H).1*x + (combine H).2.1*y ∧
      ((system b).output (Chart.infinitesimal ι) (point (jet d x) (jet u y) w)).2.snd = (combine H).2.1*x + (combine H).2.2*y
    rw [output_eq]
    simp only [combine,hp,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,
      TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,snd_jet]
    constructor <;> ring

theorem full_rank [IsAlgClosed K] (b : Fin 4 → k × k)
    (h2 : (2 : K) ≠ 0) (hchar : (64980000 : K) ≠ 0) : (system b).fullRank ι := by
  obtain ⟨d,u,v,h,hn⟩ := exists_regular_sheet hchar (shifted ι b)
  obtain ⟨a,ha,he,ha₁,ha₂⟩ := witness ι b h2 d u v h 1 0
  obtain ⟨a',hb,hf,hb₁,hb₂⟩ := witness ι b h2 d u v h 0 1
  refine ⟨point d u v,on_sheet ι b d u v h2 h,a,a',ha,hb,he,hf,?_⟩
  dsimp only
  rw [ha₁,ha₂,hb₁,hb₂]
  simpa only [mul_zero,mul_one,add_zero,zero_add,det,sq] using hn

end BeyondBox.CubicSurface
