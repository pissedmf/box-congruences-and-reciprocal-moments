module

public import BeyondBox.RankSlack.Test

/-!
# Uniform semialgebraic grids for all slack candidates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RankSlack

open BeyondBox.GranvilleCount BeyondBox.TwistParameters

open Polynomial BeyondBox.GranvilleTwists BeyondBox.RankStrata
open OAI.NumberTheory.Vojta

variable {f : ℤ[X]} {n : ℕ} {positive : Bool} {β C : ℝ}

theorem cover (hn : 6 ≤ n) (hd : f.natDegree ≤ n) (h : RegularForm (realForm f n) n)
    (bw : BW f n positive) (M : Mass f n) (Q : Binary.Models n f.coeff positive)
    (v : TruncatedHeightInequality) (hb : 0 < β) (hβ : β * (n:ℝ) = 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ → ∀ X : ℝ, 1 ≤ X →
      (Binary.conditional hn Q v).form.Tiled β δ X K 8
        (fun s w => |(argument w:ℝ)| ≤ X * (s:ℝ)^2)
        (fun s t => M.mass t * scaled (realForm f n) positive n (X^δ) s) := by
  obtain ⟨C,hc,hc'⟩ := bw
  let K := max 16 C
  have hk : 16 ≤ K := le_max_left _ _
  refine ⟨K,hc.trans_le (le_max_right _ _),?_⟩
  intro δ hδ X hX e he
  have hx := one_pos.trans_le hX
  have hl : 1 ≤ X ^ δ := Real.one_le_rpow hX hδ.le
  let P := X ^ (β/2+δ/4)
  have hp : 1 ≤ P := Real.one_le_rpow hX (by positivity)
  obtain ⟨hm,hk'⟩ := mem_product.mp he
  have hm' : 0 < e.1 := (mem_Icc.mp hm).1
  have hne : e.1*e.2 ≠ 0 := (mul_pos hm' (mem_Icc.mp hk').1).ne'
  let _ := modulus_nonzero hne
  have hlat := enlarge (hc' P (X*(e.1:ℝ)^2) hp (by positivity))
    (zero_le_one.trans hp) (le_max_right _ C : C ≤ K)
  have hs := (Binary.conditional hn Q v).form.mem
  let A := scaled (realForm f n) positive n (X ^ δ)
  obtain ⟨G⟩ := cell_data M hn h hd (fun w => hs w P) hp hne hk A
    (scaled_area h hn hβ hx hm') hlat
  obtain ⟨G',he'⟩ := G.grid
  refine ⟨G',?_⟩
  rw [he']
  exact classes_card hk hl he

end BeyondBox.RankSlack
