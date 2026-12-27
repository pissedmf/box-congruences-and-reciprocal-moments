module

public import BeyondBox.MomentGeometry.Samples
public import BeyondBox.ModularMoment.Lift
public import BeyondBox.Geometry.Converse
public import BeyondBox.Joint.Height
public import BeyondBox.MomentGeometry.Rates

/-!
# Proper scalar progressions and positive integer projections
-/

@[expose] public section

noncomputable section

section

open Finset BoxMoments BeyondBox.Sparse BeyondBox.ModularMoment
open scoped Classical

namespace BeyondBox.MomentGeometry.Arithmetic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t r K : ℕ}
  {d : Fin t → ℕ} {C₀ C v : ℝ}

abbrev Block (ι : Type) (r : ℕ) := Σ _ : ι, Fin r

abbrev flatten (ι : Type) (r : ℕ) : (Block ι r → ℤ) ≃ Digits (DigitsOf ι r) :=
  Equiv.piCurry (fun _ (_ : Fin r) => ℤ)

structure SiteBox (ι : Type) [Fintype ι] [DecidableEq ι] (d : Fin t → ℕ)
    (C₀ : ℝ) (r : ℕ) (C v : ℝ) (K : ℕ) where
  S : Sample ι d C₀
  P : Enclosure (DigitsOf ι r) S.boxes (fun _ => C)
  volume : (S.N:ℝ) ≤ (S.p:ℝ)^v
  check : S.accepted K

namespace SiteBox

variable (A : SiteBox ι d C₀ r C v K)

def read (x : Digits (DigitsOf ι r)) (i : ι) : ZMod A.S.p :=
  (A.P.a i (x i) + A.P.b i) ()

def sites : Finset (Block ι r → ℤ) :=
  ((productGrid A.P.s).filter fun x => A.read x ∈ A.S.E).image (flatten ι r).symm

theorem properties {x} (hx : x ∈ A.sites) :
    flatten ι r x ∈ productGrid A.P.s ∧ A.read (flatten ι r x) ∈ A.S.E := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [Equiv.apply_symm_apply]
  exact mem_filter.mp hy

theorem cardinality : A.S.E.card ≤ A.sites.card := by
  refine card_le_card_of_surjOn (A.read ∘ flatten ι r) ?_
  intro y hy
  have hs (i : ι) : (fun _ : Unit => y i) ∈ A.S.boxes i := by
    refine mem_image.mpr ⟨(y i).val,mem_image_of_mem _
      (Fintype.mem_piFinset.mp (A.S.sub hy) i),?_⟩
    funext
    simp
  choose x hx he using fun i => A.P.contains i _ (hs i)
  have ha : A.read x = y := funext fun i => congrFun (he i) ()
  refine ⟨(flatten ι r).symm x,mem_image_of_mem _ (mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr hx,ha.symm ▸ show y ∈ A.S.E from hy⟩),?_⟩
  rw [Function.comp_apply,Equiv.apply_symm_apply,ha]

theorem proper (i : ι) :
    Set.InjOn (fun x => (A.P.a i x + A.P.b i) ()) (A.P.s i).grid := by
  intro x hx y hy h
  exact A.P.proper i hx hy (funext fun u => by cases u; exact h)

theorem side (i : ι) (j : Fin r) : (A.P.s i).side j ≤ A.S.p := by
  let g := A.P.s i
  let F : ℕ → Fin r → ℤ := fun n => Pi.single j (n : ℤ)
  have hm (n) (hn : n ∈ range (g.side j)) : F n ∈ g.grid := by
    refine (g.mem_grid _).mpr fun k => ?_
    by_cases h : k = j
    · subst k
      simpa [F] using mem_range.mp hn
    simp [F,h,g.pos k]
  have h := card_le_card_of_injOn (fun n => (A.P.a i (F n) + A.P.b i) ())
    (s := range (g.side j)) (t := univ) (fun _ _ => mem_univ _) (by
      intro n hn m hm' hh
      simpa [F] using congrFun (A.proper i (hm n hn) (hm m hm') hh) j)
  rwa [card_range,card_univ,ZMod.card] at h

def projection (x : Block ι r → ℤ) (i : ι) :=
  (∑ j, x ⟨i,j⟩ * Lift.representative (A.P.a i (Pi.single j 1) ())) +
    Lift.representative (A.P.b i ())

theorem cast (x : Block ι r → ℤ) (i : ι) :
    (A.projection x i : ZMod A.S.p) = A.read (flatten ι r x) i := by
  let y := flatten ι r x i
  have h : ∑ j, y j • (Pi.single j (1:ℤ) : Fin r → ℤ) = y := by
    simp_rw [← Pi.single_zsmul,zsmul_eq_mul,mul_one]
    exact univ_sum_single y
  have he := congrArg (fun u => A.P.a i u ()) h
  simp only [map_sum,Finset.sum_apply,map_zsmul] at he
  simp only [Pi.smul_apply,zsmul_eq_mul] at he
  simp only [projection,Int.cast_add,Int.cast_sum,Int.cast_mul,Lift.rep_cast]
  exact congrArg (· + A.P.b i ()) he

theorem positive {x} (hx : x ∈ A.sites) (i : ι) : 0 < A.projection x i := by
  refine add_pos_of_nonneg_of_pos (sum_nonneg fun j _ =>
    mul_nonneg ?_ (Lift.rep_bounds _).1.le) (Lift.rep_bounds _).1
  exact ((Widths.mem_grid _ _).mp
    (Fintype.mem_piFinset.mp (A.properties hx).1 i) j).1

theorem determinant (hC : 0 ≤ C) (i : ι)
    (U : Submodule ℝ (Space (Fin r))) (hu : IsZLattice ℝ ((A.P.s i).lattice U)) :
    (A.P.s i).score U (A.P.a i) v ≤ Cut.geometric r * max 1 C := by
  let g := A.P.s i
  have hs : (g.grid.card : ℝ) ≤ C * (A.S.p:ℝ)^v := by
    refine (A.P.cost i).trans (mul_le_mul_of_nonneg_left
      (le_trans (Nat.cast_le.mpr ?_) A.volume) hC)
    exact card_image_le.trans (card_image_le.trans (A.S.cap i))
  have hp := zero_lt_one.trans (Sparse.prime_one A.S.p)
  let f := fun x => (A.P.a i x + A.P.b i) ()
  have hφ : phi g.grid (fun x => A.P.a i x + A.P.b i) v ≤ max 1 C := by
    have he := phi_equiv g.grid f v (AddEquiv.funUnique Unit (ZMod A.S.p)).symm
    rw [prime_phi f g.grid_nonempty (A.proper i)] at he
    exact he.le.trans (max_le_max le_rfl ((div_le_iff₀ (by positivity)).mpr hs))
  refine (g.determinant_le U (A.P.a i) (A.P.b i) v).trans
    (mul_le_mul (Cut.geometric_bounds ?_).1 hφ (phi_nonneg _ _ _)
      (zero_le_one.trans (Cut.one_le_geometric _)))
  simpa only [Fintype.card_fin] using (U.finrank_le.trans_eq finrank_euclideanSpace)

end SiteBox
end BeyondBox.MomentGeometry.Arithmetic

end

/-!
## Preserving each degree and one fixed integral path witness
-/

section

open Finset BoxMoments BeyondBox.ModularMoment BeyondBox.MomentGeometry.Contact
open scoped Classical

namespace BeyondBox.MomentGeometry.Arithmetic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t r K : ℕ}
  {d : Fin t → ℕ} {C₀ C v : ℝ}

abbrev window (ι : Type) [Fintype ι] [DecidableEq ι] (d : Fin t → ℕ) :=
  Grid.simplex ι (t + univ.sup d)

theorem permitted (j : Fin t) : Grid.simplex ι (d j) ⊆ window ι d := by
  intro e he
  exact Grid.mem_simplex.mpr ((Grid.mem_simplex.mp he).trans
    ((le_sup (mem_univ j)).trans (Nat.le_add_left _ _)))

theorem labels [Nonempty ι] (d : Fin t → ℕ) : Nonempty (Fin t ↪ window ι d) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let f : Fin t → window ι d := fun j => ⟨Pi.single i j.val,Grid.mem_simplex.mpr (by
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simpa using j.isLt.le.trans (Nat.le_add_right t (univ.sup d))
    · exact fun l _ hl => Pi.single_eq_of_ne hl _)⟩
  refine ⟨⟨f,fun j k h => Fin.ext ?_⟩⟩
  simpa [f] using congrArg (fun z : window ι d => z.val i) h

omit [DecidableEq ι] in
theorem padded {Λ : Finset (ι → ℕ)} (J : Fin t ↪ Λ) (θ : ℝ) :
    price θ (Lift.degree d J) = price θ d := by
  unfold price
  rw [← sum_subset (subset_univ (univ.image J)) (by
    intro i _ hi
    have he : i ∉ Set.range J := by simpa using hi
    simp [Lift.degree_else d J he,surcharge])]
  rw [sum_image J.injective.injOn]
  exact sum_congr rfl fun j _ => by rw [Lift.degree_row]

namespace SiteBox

variable (A : SiteBox ι d C₀ r C v K) (J : Fin t ↪ window ι d)

def matrix := Lift.coefficients d J A.S.G

theorem entry (j e : window ι d) :
    0 ≤ A.matrix J (j,e) ∧ A.matrix J (j,e) ≤ A.S.p :=
  Lift.nonneg d J A.S.G j e

theorem degree (j e : window ι d) (h : Lift.degree d J j < ∑ i, e.val i) :
    A.matrix J (j,e) = 0 := Lift.above d J A.S.G j e h

theorem accepted {x} (hx : x ∈ A.sites) :
    Regular A.S.G K (fun i => (A.projection x i : ZMod A.S.p)) := by
  simp only [A.cast]
  exact A.check _ (A.properties hx).2

theorem divisibility {x} (hx : x ∈ A.sites) (j : window ι d) :
    0 < Systems.evaluate (window ι d) (A.matrix J) j (A.projection x) ∧
    (A.S.p : ℤ) ∣ Systems.evaluate (window ι d) (A.matrix J) j (A.projection x) := by
  have h₀ : (0 : ι → ℕ) ∈ window ι d := Grid.mem_simplex.mpr (by simp)
  exact ⟨Lift.positive d J _ h₀ (A.positive hx) j,
    Lift.solution d J _ permitted A.S.degree (A.accepted hx).1 j⟩

def unit (b : Witness.Base (window ι d)) (x : Block ι r → ℤ) :=
  ¬ A.S.p ∣ (Witness.specialize (A.matrix J) (A.projection x) b).natAbs

theorem witness {x} (hx : x ∈ A.sites) :
    ∃ b ∈ Witness.tests (window ι d) K, A.unit J b x := by
  have hr : Curves.Rigid (List.ofFn A.S.G) K (fun i => (A.projection x i : ZMod A.S.p)) := by
    intro f hf
    exact (A.accepted hx).2 f hf.1 hf.2.1 fun j =>
      hf.2.2 _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  exact Lift.unit d J _ permitted A.S.degree hr

end SiteBox

end BeyondBox.MomentGeometry.Arithmetic

end
