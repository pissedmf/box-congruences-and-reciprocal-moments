module

public import BeyondBox.WeightedDiagonal.Avoid

/-!
# A constructed rational sieve and the remaining geometric inputs
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open Filter Icosahedron
namespace Rational

variable {a : ℕ} (L : Level a) {ε : ℝ}

set_option maxHeartbeats 800000 in
/-- For the rational family the residue-density, lattice and packing
fields of the sieve are proved from the explicit arithmetic box. -/
def rationalSieve (hε : 0 < ε) (hu : ε ≤ 1) : SieveData (box L ε) value where
  I := Place L.m
  Base := ℤ × ℤ
  Cell := fun i => TripleCell i.val
  q := Subtype.val
  qpos := fun i => i.property.1.pos
  normSeries := norm_series _
  base := base
  support := support L.m
  ord := ord
  square := fun x i h => ⟨i.val,1,i.property.1,le_rfl,(pow_one _).symm,square_dvd h⟩
  δ := 1/8
  δpos := by norm_num
  cut := cutoff L.m
  small := mem_cutoff
  all := fun _ => univ
  forbidden := fun i => forbidden i.val
  sub := fun _ => subset_univ _
  proper := fun i => local_proper (above_five L.divisible i).le
  J := 5
  localCount := fun i =>
    ⟨BaseCell i.val,Prod.fst,univ,rare i.val,all_card _,rare_bound _,
      fun _ _ => mem_univ _,fun b _ => by
        convert forbidden_fibre (above_five L.divisible i).le b using 1 <;> congr!⟩
  residue := residue
  bad := forbidden_of_bad
  A := (ε/4/L.m)^3
  C := 8
  D := 6
  positive := by have := L.pos; exact ⟨by positivity,by norm_num,by norm_num⟩
  lattice := by
    intro T
    filter_upwards [joint_lower L hε T] with H h y _
    convert h y using 1
    congr!
  single := by
    filter_upwards [single_upper L hε hu] with H h i hi y _
    convert h i hi y using 1
    congr!
  short := by
    filter_upwards [short_bound L hε hu] with H h
    convert h using 1
    congr!
  divisor := by
    filter_upwards [divisor_bound L hu] with H h b hb
    apply h b
    convert hb using 1
    congr!
  packing := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with H hH b _ i _ _
    convert packing L hε hu hH b i using 1
    congr!

/-- The rational construction only needs the fixed-pair resolutions,
the surface and curve data, and the specialization theory of the quintic.
No hypothesis asserts positive density of the desired parameters. -/
structure GeometricData (L : Level a) where
  models : ∀ ε : ℝ, ∀ (hε : 0 < ε) (hu : ε ≤ 1), Region ε →
    ∀ t : ℕ, 1 ≤ t → Nonempty (Resolution (rationalSieve L hε hu).screened value t)
  twists : TwistData value value
  splitting : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Region ε → ∀ H x, x ∈ box L ε H →
    Irreducible (specialization 2 (x 0) (x 1) (x 2)) → Nonempty (Splitting (x 0) (x 1) (x 2))

def build (D : GeometricData L) (hε : 0 < ε) (hu : ε ≤ 1) (hr : Region ε) :
    RationalBox a ε where
  B := box L ε
  sieve := rationalSieve L hε hu
  arch := Eventually.of_forall fun _ _ hx => box_near L hε hx
  conditions := fun _ _ hx => box_congruences L hx
  detect := fun _ _ hx _ hp hd => detected L hε hu hr hx hp hd
  splitting := D.splitting ε hε hu hr
  models := D.models ε hε hu hr
  twists := D.twists

end Rational

end BeyondBox.WeightedDiagonal
