module

public import BeyondBox.MarkedComparison.Ambient
public import BeyondBox.MarkedComparison.Coordinates

/-!
# Adapting a common dyadic range to all tags of either search
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Real

namespace Layout

variable {κ ι γ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ] [Fintype ι]
    {D : Layout κ} {J : Option κ → Finset ℕ} {s : ℤ} {X K w : ℕ} {t : Tag}

/-- Uniform geometric conditions. The division count is for one designated
band of each tag. No other band needs any subdivision. -/
structure Location (D : Layout κ) (X K w : ℕ) where
  divisions : ℕ
  hX : 0 < X
  hY : D.Y ≤ 2^divisions
  above : ∀ u : Slot κ, log w ≤ D.lower u
  logWidth : ∀ u : Slot κ, (K:ℝ) * D.upper u ≤ log X

namespace Location

variable (G : Location D X K w) (V : Ambient J s X)
    (A : (D.search K).Labels t (Option ι))

def geometry (I : Partition.Intervals J ((D.search K).coord t.1) γ)
    (hI : ∀ y, ∀ c ∈ I.cells y, I.upper y c ≤ V.ceiling ((D.search K).coord t.1))
    (hk : Fintype.card (Option ι) = K)
    {F : ℝ} (hF : 0 ≤ F) (hC : ∀ y, ((I.cells y).card:ℝ) ≤ F) :
    ((Partition.fromBox A V.positive I).chart (Partition.positive_box V.positive)).Geometry s X w where
  Y := D.Y
  j := A.index
  residue := (Slot.decode (κ := κ) t.1).2.2.val
  divisions := G.divisions
  origin := V.origin
  windows := V.windows
  F := F
  hX := G.hX
  hF := hF
  hY := G.hY
  band := D.bands_eq A
  distinct := A.inj
  small_residue := (Slot.decode (κ := κ) t.1).2.2.isLt
  congruent := fun i => (D.band_index A i).1
  above := fun i => (G.above _).trans (D.band_index A i).2.1
  logWidth := by
    refine (sum_le_sum fun i _ => (D.band_index A i).2.2).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,hk]
    exact G.logWidth _
  base_pos := V.pos
  upper := V.upper
  hC := fun y _ => hC y
  hc := V.endpoint A I hI
  range := V.shifted (Partition.fromBox A V.positive I)

omit [DecidableEq κ] [Fintype ι] in
theorem selected_piece {n : ℕ}
    (hp : (piece (dyadicBand D.Y (A.index none)) n).Nonempty) :
    D.lower (Slot.decode t.1) < log ((2*2^n : ℕ):ℝ) := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨h,_,hu⟩ := mem_filter.mp hp
  refine ((D.band_index A none).2.1.trans_lt (mem_filter.mp h).2.2.1).trans_le ?_
  exact log_le_log (by exact_mod_cast (band_prime h).pos) (by exact_mod_cast hu)

end Location

end Layout

end BeyondBox.MarkedComparison
