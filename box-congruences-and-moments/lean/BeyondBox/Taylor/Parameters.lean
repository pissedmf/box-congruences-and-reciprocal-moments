module

public import BeyondBox.Taylor.Equation
public import BeyondBox.Osculation.Jets

/-!
# Changes of parameter preserve nonzero jets
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Jet
open scoped Classical

namespace BeyondBox.Taylor

variable {F : Type*} [Field F] {n m J : ℕ} {p q x y : F[X]}

open BoxMoments

theorem Same.inside (p : F[X]) (h : Same n x y) : Same n (p.comp x) (p.comp y) := by
  rw [Same,comp_eq_aeval,comp_eq_aeval,aeval_def,aeval_def,hom_eval₂,hom_eval₂]
  rw [show cut n F x = cut n F y from h]

theorem survives (hp : p.eval 0 = 0) (ha : p.coeff 1 ≠ 0) (hx : x.eval 0 = 0)
    (hn : ¬ Same J x 0) : ¬ Same J (p.comp x) 0 := by
  have hd : ¬ X ∣ p.divX.comp x := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_comp,hx,← coeff_zero_eq_eval_zero,coeff_divX]
    exact ha
  have he := p.divX_mul_X_add
  rw [coeff_zero_eq_eval_zero,hp,map_zero,add_zero] at he
  rw [same,sub_zero] at hn ⊢
  intro h
  rw [← he,mul_comp,X_comp] at h
  exact hn (prime_X.pow_dvd_of_dvd_mul_left _ hd h)

def truncate (m : ℕ) (p : F[X]) : F[X] :=
  Path.paths (K := m) (fun i : Path.Slots Unit m => p.coeff i.2.val) ()

theorem low (p : F[X]) (m : ℕ) : (truncate m p).natDegree ≤ m :=
  Path.paths_degree _ _

theorem retain (p : F[X]) (m : ℕ) : Same m (truncate m p) p := by
  rw [same_iff]
  intro i hi
  exact Path.paths_coeff _ _ ⟨i,Nat.lt_succ_of_le hi⟩

theorem drop (h : ∀ i ∈ Ioc m J, p.coeff i = 0) :
    Same J p (truncate m p) := by
  rw [same_iff]
  intro i hi
  by_cases he : i ≤ m
  · exact same_iff.mp (retain p m).symm i he
  rw [h i (mem_Ioc.mpr ⟨lt_of_not_ge he,hi⟩),
    coeff_eq_zero_of_natDegree_lt ((low p m).trans_lt (lt_of_not_ge he))]

theorem scaled (p : F[X]) (a : F) (n : ℕ) :
    (p.comp (C a * X)).coeff n = p.coeff n * a^n := by
  have h := (retain p n).comp (x := C a * X) (by simp)
  rw [← same_iff.mp h n le_rfl]
  let s : Path.Slots Unit n → F := fun i => p.coeff i.2.val
  change (compRingHom (C a * X) (Path.paths s ())).coeff n = _
  rw [← Systems.change_parameter]
  exact Path.paths_coeff _ _ (Fin.last n)

end BeyondBox.Taylor
