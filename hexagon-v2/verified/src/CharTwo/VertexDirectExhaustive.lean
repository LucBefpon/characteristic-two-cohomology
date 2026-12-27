import CharTwo.VertexDirectDegree
import CharTwo.VertexDirectSupport

/-!
# The full internal grading on ordinary Ext

Over a Noetherian ring, the projections of a class give a finite
decomposition in the subspaces used by the colimit. Finiteness is
proved on cohomology, without imposing it on coinduced cochains.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} (L : Internal U) {m n : ℕ}

theorem remainder_value (S : Finset ℤ) (z : AllZ U m n) :
    (z - ∑ j ∈ S, forgetZ U m n j (selectZ L m n j z)).val 1 =
      remainder L (n+1) S 0 (z.val 1) := by
  let f : AllZ U m n →ₗ[K] I K R (n+1) := {
    toFun x := x.val 1
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  change f (z - ∑ j ∈ S, forgetZ U m n j (selectZ L m n j z)) = _
  rw [map_sub,map_sum,remainder_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_zero]
  exact selectMap_one L z.val j

theorem allClass_boundary (z : AllZ U m n) (b : Maps U m n) (hb : n = 0 → b = 0)
    (he : z.val 1 = differential K R n (b 1)) : allClass U m n z = 0 := by
  have he' : z.val = d U m n b := maps_ext he
  cases n with
  | zero =>
    rw [hb rfl,map_zero] at he'
    rw [show z = 0 from Subtype.ext he',map_zero]
  | succ n =>
    exact (Submodule.Quotient.mk_eq_zero (AllB U m (n+1))).mpr
      ((mem_extBoundaries z).mpr ⟨b,fun a => LinearMap.congr_fun he'.symm a⟩)

variable [CharP K 2] [IsNoetherianRing R]

theorem sum_components (x : All U m n) :
    ∃ S : Finset ℤ, (∑ j ∈ S, forget U m n j (select L m n j x)) = x := by
  obtain ⟨z,rfl⟩ := allClass_surjective U _ _ x
  obtain ⟨S,b,hb,hS⟩ := Presentation.finite_support L n (sourcePresentation L m) z.val
    ((mem_extCycles z.val).mp z.property)
  let y := z - ∑ j ∈ S, forgetZ U m n j (selectZ L m n j z)
  have he : allClass U m n y = 0 :=
    allClass_boundary y b hb ((remainder_value L S z).trans (hS (0 : Fin 1)))
  unfold y at he
  rw [map_sub,map_sum,sub_eq_zero] at he
  exact ⟨S,he.symm⟩

include L in
theorem exhaustive (m n : ℕ) : (⨆ j, (forget U m n j).range) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  obtain ⟨S,hS⟩ := sum_components L x
  rw [←hS]
  refine Submodule.sum_mem _ fun j _ => ?_
  exact (le_iSup (fun i => (forget U m n i).range) j) ⟨_,rfl⟩

include L in
theorem internal_ext (m n : ℕ) :
    iSupIndep (fun j => (forget U m n j).range) ∧ (⨆ j, (forget U m n j).range) = ⊤ :=
  ⟨independent L m n,exhaustive L m n⟩

end
end CharTwo.Canonical.Direct
