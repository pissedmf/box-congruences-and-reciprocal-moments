module

public import BeyondBox.CurveValuation.Stage
public import BeyondBox.CurveValuation.Fractions
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Rescaled orders and perturbations invisible in the residue field
-/

@[expose] public section

noncomputable section

open Filter Polynomial BeyondBox.Size BoxMoments BoxMoments.Scaling
open scoped Classical Topology

namespace BeyondBox.CurveValuation

open Stage

variable {ι I : Type} {U : Stream ι} {T : Tape U}

theorem Poly.stable {F : Type} [Field F] {D : Value F} (P : Poly D)
    {p q : F[X]} (hp : p ≠ 0) (h : p ≠ q → P.v p < P.v (p-q)) :
    q ≠ 0 ∧ P.v p = P.v q := by
  by_cases he : p = q
  · subst q; exact ⟨hp,rfl⟩
  have ht := h he
  have hq : q ≠ 0 := by
    intro hz
    rw [hz,sub_zero] at ht
    exact ht.false
  have hv : P.v (q-p) = P.v (p-q) := by
    have hn := sub_ne_zero.mpr he
    have h₁ := P.mul (neg_ne_zero.mpr hn) (neg_ne_zero.mpr hn)
    rw [neg_mul_neg,P.mul hn hn,neg_sub] at h₁
    linarith
  refine ⟨hq,le_antisymm ?_ ?_⟩
  · have hg := P.add (sub_ne_zero.mpr (Ne.symm he)) hp
      (by rwa [sub_add_cancel])
    rw [sub_add_cancel,hv,min_eq_right ht.le] at hg
    exact hg
  have hg := P.add (sub_ne_zero.mpr he) hq (by rwa [sub_add_cancel])
  rw [sub_add_cancel,min_le_iff] at hg
  exact hg.resolve_left ht.not_ge

def slope (T : Tape U) (s : Stage ι I) (P : Poly (T.v s.2)) :=
  P.v X * T.length s.2 / rho s

structure Gauge (T : Tape U) (I : Type) where
  atIndex : ∀ s : Stage ι I, Poly (T.v s.2)
  height : ℝ
  tendsto : Tendsto (fun s => slope T s (atIndex s)) (l U I) (𝓝 height)

namespace Gauge

variable (P : Gauge T I) {p q : T.Code} {r t : ℝ}

def rate (p : T.Code) (s : Stage ι I) := (P.atIndex s).v (T.read s.2 p) / rho s
def fall (s : Stage ι I) := max 0 (-(slope T s (P.atIndex s)))
def loss := max 0 (-P.height)

theorem falling : Tendsto P.fall (l U I) (𝓝 P.loss) :=
  tendsto_const_nhds.max P.tendsto.neg

def Good (p : T.Code) (r : ℝ) :=
  (∀ᶠ s : Stage ι I in l U I, T.read s.2 p ≠ 0) ∧ Tendsto (P.rate p) (l U I) (𝓝 r)

theorem estimate (s : Stage ι I) {a c : ℝ} (hp : T.read s.2 p ≠ 0)
    (hg : ∀ n, (T.v s.2).high ((T.read s.2 p).coeff n) a)
    (hd : ((T.read s.2 p).natDegree:ℝ) ≤ c * T.length s.2) :
    a / rho s - c * P.fall s ≤ P.rate p s := by
  have h := (P.atIndex s).lower hg hp
  have hx : P.fall s = T.length s.2 *
      max 0 (-(P.atIndex s).v X) / rho s := by
    unfold fall slope
    rw [← neg_div,← neg_mul,mul_comm (-_),mul_max_of_nonneg _ _ (T.pos s.2).le,
      mul_zero,← max_div_div_right (pos s).le,zero_div]
  rw [hx,← mul_div_assoc,← sub_div]
  exact div_le_div_of_nonneg_right
    ((sub_le_sub_left (by rw [← mul_assoc]
                          exact mul_le_mul_of_nonneg_right hd (le_max_left _ _)) a).trans h)
    (pos s).le

theorem null (h : T.decode p = 0) (B : ℝ) :
    ∀ᶠ s : Stage ι I in l U I, T.read s.2 p ≠ 0 → B < P.rate p s := by
  obtain ⟨a,ha,he⟩ := T.null h
  obtain ⟨c,_,hc⟩ := T.degree p
  have ht : Tendsto (fun s => (B + c * P.fall s) * rho s) (l U I) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := B) |>.add (P.falling.const_mul c)).mul (tends U I)
  filter_upwards [project I he,project I hc,ht.eventually (gt_mem_nhds ha)] with s hs hd hb
  intro hn
  exact lt_of_lt_of_le (lt_sub_iff_add_lt.mpr ((lt_div_iff₀ (pos s)).mpr hb))
    (P.estimate s hn ((T.test s.2 _ _).mp ((T.test_read s.2 p a).mpr hs)) hd)

theorem shift {b : ι → ℕ} (hb : T.Bounded b)
    (ht : Tendsto (fun i => (b i:ℝ)/T.length i) U.l (𝓝 0)) :
    P.Good (Tape.shift hb) 0 := by
  refine ⟨Eventually.of_forall fun s => ?_,?_⟩
  · rw [Tape.shift_read]
    exact pow_ne_zero _ X_ne_zero
  have hh : Tendsto (fun s => (b s.2:ℝ) / T.length s.2) (l U I) (𝓝 0) :=
    fun _ hs => project I (ht hs)
  have hh' := hh.mul P.tendsto
  rw [zero_mul] at hh'
  refine hh'.congr' (Eventually.of_forall fun s => ?_)
  simp only [rate,Tape.shift_read,(P.atIndex s).pow X_ne_zero,slope]
  have hp := (T.pos s.2).ne'
  field_simp

theorem keep (h : T.decode p = T.decode q) (hp : P.Good p r) : P.Good q r := by
  have hg : T.decode (p-q) = 0 := by rw [map_sub,h,sub_self]
  have ha : ∀ᶠ s : Stage ι I in l U I, T.read s.2 q ≠ 0 ∧ P.rate p s = P.rate q s := by
    filter_upwards [P.null hg (r+1),hp.1,hp.2.eventually
      (gt_mem_nhds (lt_add_one r))] with s hs hn ht
    have he : T.read s.2 p ≠ T.read s.2 q →
        (P.atIndex s).v (T.read s.2 p) <
          (P.atIndex s).v (T.read s.2 p - T.read s.2 q) := by
      intro hne
      have hv := lt_trans ht (hs (by rw [map_sub]; exact sub_ne_zero.mpr hne))
      unfold rate at hv
      rw [map_sub] at hv
      exact (div_lt_div_iff_of_pos_right (pos s)).mp hv
    obtain ⟨hn',hv⟩ := (P.atIndex s).stable hn he
    exact ⟨hn',congrArg (· / rho s) hv⟩
  exact ⟨ha.mono fun _ h => h.1,hp.2.congr' (ha.mono fun _ h => h.2)⟩

end Gauge

end BeyondBox.CurveValuation
