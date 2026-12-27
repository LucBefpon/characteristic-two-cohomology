import PhaseTwo.IsotypicCoordinates

/-! # The center acts by one scalar on an entire isotypic row -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
variable {E B N I : Type} [Field E] [CommRing B] [Algebra E B] [AddCommGroup N] [Module E N]
    {J : AffineGroup E B} {W : J.Representation N}
variable {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module E (U i)] {n : I → ℕ}
namespace Rows
variable (r : Rows W I U n)

theorem hom {T : Module.End E N} (h : W.Intertwines W T)
    (i j : I) (k : Fin (n i)) (l : Fin (n j)) :
    (r.act j).Intertwines (r.act i) ((r.read i k).comp (T.comp (r.put j l))) := by
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  simp only [LinearMap.comp_apply]
  rw [← r.read_action,(Bar.FiniteGroup.intertwines_all _ _ _).mp h,r.put_action]

theorem entry_zero {T : Module.End E N} (h : W.Intertwines W T)
    {i j : I} (hij : i ≠ j) (k : Fin (n i)) (l : Fin (n j)) (x : U j) :
    r.read i k (T (r.put j l x)) = 0 :=
  LinearMap.congr_fun (r.orth j i hij.symm _ (r.hom h i j k l)) x

theorem row_zero {T : Module.End E N} (h : W.Intertwines W T)
    {i j : I} (hij : i ≠ j) (k : Fin (n i)) (x : N) :
    r.read i k (T (r.row j x)) = 0 := by
  rw [← r.row_sum,map_sum,map_sum]
  exact Finset.sum_eq_zero fun _ _ => r.entry_zero h hij _ _ _

theorem row_central [Fintype I] (i : I) (T : Module.End E N) (h : W.Intertwines W T) :
    Commute (r.row i) T := by
  apply LinearMap.ext
  intro x
  change r.row i (T x) = T (r.row i x)
  apply r.ext
  intro j k
  by_cases hij : j = i
  · subst j
    rw [r.read_row]
    calc
      _ = r.read i k (T (∑ j, r.row j x)) := by rw [r.total]
      _ = _ := by
        rw [map_sum,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
        exact fun _ _ hne => r.row_zero h hne.symm _ _
  rw [r.read_away hij,r.row_zero h hij]

theorem matrix_rational (i : I) (k l : Fin (n i)) :
    W.Intertwines W ((r.put i k).comp (r.read i l)) := by
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,r.put_action,r.read_action]

/-- Commuting with the maps between copies forces the same scalar on each copy. -/
theorem row_scalar (T : Module.End E N) (h : W.Intertwines W T)
    (hc : ∀ Z, W.Intertwines W Z → Commute T Z) (i : I) :
    ∃ c : E, (r.row i).comp T = c • r.row i := by
  let k : Fin (n i) := ⟨0,r.positive i⟩
  obtain ⟨c,he⟩ := r.scalar i _ (r.hom h i i k k)
  refine ⟨c,LinearMap.ext fun x => ?_⟩
  rw [LinearMap.comp_apply,LinearMap.smul_apply]
  apply r.ext
  intro j l
  rw [map_smul]
  by_cases hj : j = i
  · subst j
    rw [r.read_row,r.read_row]
    have hm : T (r.put i k (r.read i l x)) = r.put i k (r.read i l (T x)) :=
      LinearMap.congr_fun (hc _ (r.matrix_rational i k l)).eq x
    have hs := LinearMap.congr_fun he (r.read i l x)
    rwa [LinearMap.comp_apply,LinearMap.comp_apply,hm,r.read_put,LinearMap.smul_apply,
      LinearMap.id_apply] at hs
  rw [r.read_away hj,r.read_away hj,smul_zero]

end Rows
end
end PhaseTwo.Isotypic
