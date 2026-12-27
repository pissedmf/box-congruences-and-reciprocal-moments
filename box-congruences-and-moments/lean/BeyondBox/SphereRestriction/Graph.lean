module

public import BeyondBox.SphereRestriction.Projected
public import BeyondBox.SphereRestriction.Coordinates
public import Mathlib.Tactic.FinCases

/-!
# A holomorphic graph chart on a moving sphere section
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open scoped Topology

private lemma sum_three {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Fin 3 → ℂ) : ∑ l, f l = f i + f j + f k := by
  have hu : ({i,j,k} : Finset (Fin 3)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [hij, hik, hjk]
  rw [← hu]
  simp [hij, hik, hjk, add_assoc]

private def edge (i k : Fin 3) (v : ℂ) : CPt :=
  fun l => if l = i then 1 else if l = k then v else 0

private lemma edge_tangent {x : CPt} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (h : x k ≠ 0) :
    TangentPair x (edge i k (-x i / x k)) (edge j k (-x j / x k)) := by
  have he (f : CPt) : lin f (edge i k (-x i / x k)) = f i + f k * (-x i / x k) := by
    rw [lin, sum_three hij hik hjk]
    simp [edge, hij.symm, hik.symm, hjk]
  have hf (f : CPt) : lin f (edge j k (-x j / x k)) = f j + f k * (-x j / x k) := by
    rw [lin, sum_three hij hik hjk]
    simp [edge, hij, hik, hjk.symm]
  have hc (u v : CPt) : lin u v = lin v u := sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨by rw [he, mul_div_cancel₀ _ h, add_neg_cancel],
    by rw [hf, mul_div_cancel₀ _ h, add_neg_cancel], ?_, ?_⟩
  · intro a b hab
    exact ⟨by simpa [edge, hij, hik] using congrFun hab i,
      by simpa [edge, hij.symm, hjk] using congrFun hab j⟩
  · intro z hu hv
    rw [hc, he] at hu
    rw [hc, hf] at hv
    refine ⟨z k / x k, ?_⟩
    intro l
    have hl : l = i ∨ l = j ∨ l = k := by omega
    rcases hl with rfl | rfl | rfl
    · field_simp at hu ⊢
      linear_combination hu
    · field_simp at hv ⊢
      linear_combination hv
    · exact (div_mul_cancel₀ _ h).symm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- A translated site in two analytic coordinate directions. -/
def moved (X U V : Plane P → CPt) (t : Plane P) : CPt :=
  X t + (t.1.1 • U t + t.1.2 • V t)

/-- A graph chart for the sphere along any analytic critical section.
The two freely varying coordinates are recovered by projection. -/
theorem sphere_graph {X : Plane P → CPt} {z : Plane P} (hz : z.1 = 0)
    (hx : ∀ i, AnalyticAt ℂ (fun t => X t i) z)
    (hs : ∀ᶠ t in 𝓝 z, ∑ i, X t i ^ 2 = 1) :
    ∃ U V : Plane P → CPt,
      (∀ l, AnalyticAt ℂ (fun t => U t l) z) ∧
      (∀ l, AnalyticAt ℂ (fun t => V t l) z) ∧ TangentPair (X z) (U z) (V z) ∧
      (∀ᶠ t in 𝓝 z, ∑ l, (moved X U V t l)^2 = 1) ∧
      ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ X z k ≠ 0 ∧
        ∀ t, moved X U V t i = X t i + t.1.1 ∧
        moved X U V t j = X t j + t.1.2 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, X z k ≠ 0 := by
    by_contra! h
    simpa [h] using hs.self_of_nhds
  obtain ⟨i,j,hij,hik,hjk⟩ : ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    fin_cases k
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  have hz1 : z.1.1 = 0 := congrArg Prod.fst hz
  have hz2 : z.1.2 = 0 := congrArg Prod.snd hz
  have hFirst : AnalyticAt ℂ (fun t : Plane P => t.1.1) z :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp
      ((ContinuousLinearMap.fst ℂ (ℂ × ℂ) P).analyticAt z)
  have hSecond : AnalyticAt ℂ (fun t : Plane P => t.1.2) z :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp
      ((ContinuousLinearMap.fst ℂ (ℂ × ℂ) P).analyticAt z)
  let F (t : Plane P) := 1 - (X t i + t.1.1)^2 - (X t j + t.1.2)^2
  have hF : AnalyticAt ℂ F z := by unfold F; fun_prop
  have hf : F z = X z k ^ 2 := by
    have he := hs.self_of_nhds
    rw [sum_three hij hik hjk] at he
    simp only [F, hz1, hz2, add_zero]
    linear_combination -he
  obtain ⟨r, hr, hr0, hr2⟩ := analytic_square_root hF (by rw [hf]; exact pow_ne_zero 2 hk)
  let g (t : Plane P) := r t / r z * X z k
  have hg : AnalyticAt ℂ g z := by unfold g; fun_prop
  have hg0 : g z = X z k := by unfold g; rw [div_self hr0, one_mul]
  have hn : g z + X z k ≠ 0 := by rw [hg0, ← two_mul]; exact mul_ne_zero two_ne_zero hk
  let u (t : Plane P) := -(2*X t i + t.1.1) / (g t + X t k)
  let v (t : Plane P) := -(2*X t j + t.1.2) / (g t + X t k)
  have hu : AnalyticAt ℂ u z := by unfold u; fun_prop (disch := exact hn)
  have hv : AnalyticAt ℂ v z := by unfold v; fun_prop (disch := exact hn)
  let U (t : Plane P) := edge i k (u t)
  let V (t : Plane P) := edge j k (v t)
  have hi (t) : moved X U V t i = X t i + t.1.1 := by
    simp [moved, U, V, edge, hij, hik]
  have hj (t) : moved X U V t j = X t j + t.1.2 := by
    simp [moved, U, V, edge, hij.symm, hjk]
  refine ⟨U, V, ?_, ?_, ?_, ?_, i, j, k, hij, hik, hjk, hk, fun t => ⟨hi t, hj t⟩⟩
  · intro l
    unfold U edge
    split_ifs <;> first | exact analyticAt_const | exact hu
  · intro l
    unfold V edge
    split_ifs <;> first | exact analyticAt_const | exact hv
  · have hu' : u z = -X z i / X z k := by
      simp only [u, hz1, add_zero, hg0, ← two_mul]
      field_simp
    have hv' : v z = -X z j / X z k := by
      simp only [v, hz2, add_zero, hg0, ← two_mul]
      field_simp
    unfold U V
    rw [hu', hv']
    exact edge_tangent hij hik hjk hk
  · filter_upwards [hs, hr2, (hg.continuousAt.add (hx k).continuousAt).eventually_ne hn]
      with t ht hrt hne
    have hgt : g t ^ 2 = F t := by
      unfold g
      rw [mul_pow, div_pow, hrt, ← hf, ← hr2.self_of_nhds, div_mul_cancel₀ _ (pow_ne_zero _ hr0)]
    rw [sum_three hij hik hjk] at ht ⊢
    have hkt : moved X U V t k = g t := by
      simp only [moved, U, V, edge, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ite_eq_right hik.symm, ite_eq_right hjk.symm, ite_true, u, v]
      change g t + X t k ≠ 0 at hne
      unfold F at hgt
      field_simp
      linear_combination ht - hgt
    rw [hi, hj, hkt, hgt]
    unfold F
    ring

/-- The graph is a local analytic parametrization of the entire sphere near
the base point. The inverse subtracts the centre in the two free coordinates. -/
def SphereChart (w : P) (q : P → CPt) (y : Plane P → CPt) : Prop :=
  ∃ π : CPt × P → Plane P, AnalyticAt ℂ π (q w,w) ∧
    (∀ t, π (y t, t.2) = t) ∧ (∀ s, (π s).2 = s.2) ∧
    ∀ᶠ s in 𝓝 (q w,w), (∑ i, s.1 i ^ 2) = 1 → y (π s) = s.1

lemma sphere_chart {q : P → CPt} {y : Plane P → CPt} {w : P}
    (hq : AnalyticAt ℂ q w) (hy : AnalyticAt ℂ y (0,w))
    (hy0 : y (0,w) = q w)
    (hs : ∀ᶠ t in 𝓝 ((0,w) : Plane P), ∑ i, y t i ^ 2 = 1)
    (hf : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ q w k ≠ 0 ∧
      ∀ t, y t i = q t.2 i + t.1.1 ∧ y t j = q t.2 j + t.1.2) :
    SphereChart w q y := by
  obtain ⟨i,j,k,hij,hik,hjk,hk,hfree⟩ := hf
  let π (s : CPt × P) := ((s.1 i - q s.2 i, s.1 j - q s.2 j), s.2)
  have hπ : AnalyticAt ℂ π (q w,w) := by
    have hp (l : Fin 3) : AnalyticAt ℂ (fun s : CPt × P => s.1 l) (q w,w) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) l).analyticAt _).comp
        ((ContinuousLinearMap.fst ℂ CPt P).analyticAt (q w, w))
    have hq' (l : Fin 3) : AnalyticAt ℂ (fun s : CPt × P => q s.2 l) (q w,w) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) l).analyticAt _).comp
        (hq.comp ((ContinuousLinearMap.snd ℂ CPt P).analyticAt (q w, w)))
    exact (((hp i).sub (hq' i)).prod ((hp j).sub (hq' j))).prod analyticAt_snd
  have hi (t : Plane P) : π (y t,t.2) = t := by
    simp [π, (hfree t).1, (hfree t).2]
  refine ⟨π, hπ, hi, fun _ => rfl, ?_⟩
  have hπ0 : π (q w,w) = (0,w) := by simp [π]
  have ht : Filter.Tendsto π (𝓝 (q w,w)) (𝓝 (0,w)) := by
    have ht := hπ.continuousAt.tendsto
    rw [hπ0] at ht
    exact ht
  have hty : ContinuousAt (fun s : CPt × P => y (π s)) (q w,w) := by
    change Filter.Tendsto (fun s => y (π s)) (𝓝 (q w,w)) (𝓝 (y (π (q w,w))))
    rw [hπ0]
    exact hy.continuousAt.tendsto.comp ht
  have hcont : ContinuousAt (fun s : CPt × P => y (π s) k + s.1 k) (q w,w) :=
    ((continuous_apply k).continuousAt.comp hty).add
      ((continuous_apply k).continuousAt.comp continuousAt_fst)
  have hne : y (π (q w,w)) k + q w k ≠ 0 := by
    rw [hπ0, hy0, ← two_mul]
    exact mul_ne_zero two_ne_zero hk
  filter_upwards [ht.eventually hs, hcont.eventually_ne hne] with s hys hn
  intro hss
  have hu : y (π s) i = s.1 i := by rw [(hfree _).1]; simp [π]
  have hv : y (π s) j = s.1 j := by rw [(hfree _).2]; simp [π]
  rw [sum_three hij hik hjk, hu, hv] at hys
  rw [sum_three hij hik hjk] at hss
  have hprod : (y (π s) k - s.1 k) * (y (π s) k + s.1 k) = 0 := by
    linear_combination hys - hss
  have hw := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hn)
  funext l
  have hl : l = i ∨ l = j ∨ l = k := by omega
  rcases hl with rfl | rfl | rfl
  · exact hu
  · exact hv
  · exact hw

end BeyondBox.SphereRestriction
