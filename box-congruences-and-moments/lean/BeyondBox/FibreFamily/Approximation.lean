module

public import BeyondBox.FibreFamily.Truncate
public import BeyondBox.FibreFamily.Sequence
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Laurent representatives of the Taylor coefficients on the same ultrafilter
-/

@[expose] public section

noncomputable section

open Finset Filter Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size BeyondBox.Jet
open scoped Classical

namespace BeyondBox.FibreFamily

open scoped Topology

variable {ι : Type} {U : Stream ι} {d N : ℕ} {γ : Fin 2 → ℝ}

local instance : Module ℤ U.Limit := AddCommGroup.toIntModule _
local instance (i : ι) : Module ℤ (U.F i) := AddCommGroup.toIntModule _

theorem realized (A : Action U) (x : U.Ring) (n : ℕ) :
    ∃ y : U.Ring, U.take y = jet A.act n (U.take x) ∧
      ∀ i, U.read i y = jet (A.op i) n (U.read i x) := by
  induction n with
  | zero => exact ⟨x,rfl,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨y,hy,he⟩ := ih
    refine ⟨A.move y,?_,fun i => ?_⟩
    · rw [step,← hy,A.induced]
    rw [step,A.read,he]

theorem unit_scalar (hg : U.Growing) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ i in U.l, (U.D i).Exact (n:U.F i) 0 := by
  filter_upwards [hg n hn] with i hi
  have he := ((U.D i).unit_iff (n : (U.D i).ring)).mp
    (by rwa [map_natCast])
  rw [← map_natCast (U.D i).ring.subtype n]
  exact he

theorem divide_approx (x : U.Ring) {n : ℕ} (hn : 0 < n) (hg : U.Growing)
    {η : ℝ} (hη : 0 < η) (S : ∀ i, U.F i → Prop)
    (h : ∀ᶠ i in U.l, ∃ y, S i y ∧ (U.D i).high (y * n - U.read i x) η) :
    ∃ y : U.Ring, U.take y = U.take x / (n : U.Limit) ∧ ∀ᶠ i in U.l, S i (U.read i y) := by
  let P (i : ι) (y : U.F i) := S i y ∧ (U.D i).high (y * n - U.read i x) η
  let f (i : ι) : U.F i := if h : ∃ y, P i y then h.choose else 0
  have he : ∀ᶠ i in U.l, P i (f i) := by
    filter_upwards [h] with i hi
    unfold f
    split
    · rename_i h'
      exact h'.choose_spec
    rename_i h'
    exact False.elim (h' hi)
  have hm : f ∈ U.moderate := by
    intro t ht
    filter_upwards [he,U.at_level x ht,unit_scalar hg hn] with i hi hx hunit
    have hv := (U.D i).add ((U.D i).lower hi.2 (ht.le.trans hη.le)) hx
    rw [sub_add_cancel,mul_comm] at hv
    simpa only [sub_zero] using hunit.cancel hv
  let y : U.Ring := ⟨f,hm⟩
  refine ⟨y,?_,he.mono fun _ hi => hi.1⟩
  have : CharZero U.Limit := U.char_zero hg
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'),← map_natCast U.take n,← map_mul,U.eq]
  refine ⟨η,hη,?_⟩
  filter_upwards [he] with i hi
  rw [map_mul,map_natCast]
  exact hi.2

namespace Sequence

variable (H : Sequence U d N γ)

theorem tendsto : Tendsto (fun i => (H.b i:ℝ)/H.m i) U.l (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun i => ha.trans_le (by positivity)
  intro a ha
  filter_upwards [H.negligible (a/2) (by linarith)] with i hi
  rw [mul_one_div] at hi
  linarith

theorem jet_approx (j : Fin 2) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ y : U.Ring,
      U.take y = jet H.source.direction.main n (U.take (H.source.coordinate j)) /
        (n.factorial : U.Limit) ∧
      ∀ᶠ i in U.l, ∃ p : Polynomial (H.A i),
        U.read i y = aeval (H.z i) p / H.z i ^ H.b i ∧
        (p.natDegree:ℝ) ≤ (γ j + η)*H.m i ∧
        ∀ c, (U.D i).high (p.coeff c) (-(H.b i:ℝ)/H.m i) := by
  let L := H.source.samples.data
  obtain ⟨x,hx,he⟩ := realized L.main (H.source.coordinate j) n
  change U.take x = jet H.source.direction.main n _ at hx
  rw [← hx]
  refine divide_approx x (Nat.factorial_pos n) H.grows (half_pos hη)
    (fun i y => ∃ p : Polynomial (H.A i), y = aeval (H.z i) p / H.z i ^ H.b i ∧
      (p.natDegree:ℝ) ≤ (γ j + η)*H.m i ∧
      ∀ c, (U.D i).high (p.coeff c) (-(H.b i:ℝ)/H.m i)) ?_
  filter_upwards [H.negligible (η/2) (half_pos hη),
    unit_scalar H.grows (Nat.factorial_pos n)] with i hb hn
  obtain ⟨p,hp,hu,hd⟩ := (H.site i).trim (H.gauss i) j (L.belongs i) n hn hη hb
  refine ⟨_,⟨p,rfl,hp,hu⟩,?_⟩
  rw [he]
  exact hd

end Sequence

end BeyondBox.FibreFamily
