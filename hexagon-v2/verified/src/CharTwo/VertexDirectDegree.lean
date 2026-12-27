import CharTwo.VertexDirectOrdinaryMaps

/-!
# The colimit on homogeneous subspaces of the ungraded Ext groups

This formulation literally takes subspaces of ordinary Ext. Each
transition is the restriction of the quotient pullback on ordinary Ext.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
universe v
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} (L : Internal U) {m k l n : ℕ} {j : ℤ}

include L in
theorem independent (m n : ℕ) : iSupIndep (fun j => (forget U m n j).range) := by
  rw [iSupIndep_def]
  intro i
  have hle : (⨆ j, ⨆ (_ : j ≠ i), (forget U m n j).range) ≤ LinearMap.ker (select L m n i) := by
    refine iSup_le fun j => iSup_le fun h x hx => ?_
    obtain ⟨y,rfl⟩ := hx
    exact LinearMap.mem_ker.mpr (select_other L y h.symm)
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨x,rfl⟩ hx
  have h := (select_forget L x).symm.trans (LinearMap.mem_ker.mp (hle hx))
  rw [h,map_zero]

theorem degreeMap_id (x : Degree U m n j) : degreeMap U le_rfl n j x = x :=
  Subtype.ext (allTransition_id _)

theorem degreeMap_comp (h : m ≤ k) (e : k ≤ l) (x : Degree U m n j) :
    degreeMap U e n j (degreeMap U h n j x) = degreeMap U (h.trans e) n j x :=
  Subtype.ext (allTransition_comp h e _)

def degreeInclusion (m n : ℕ) (j : ℤ) : Degree U m n j →ₗ[K] LocalCohomology U n j :=
  (inclusion U m n j).comp (ordinaryEquiv L m n j).symm.toLinearMap

theorem degreeInclusion_apply (x : Piece U m n j) :
    degreeInclusion L m n j (ordinaryEquiv L m n j x) = inclusion U m n j x :=
  congrArg (inclusion U m n j) ((ordinaryEquiv L m n j).symm_apply_apply x)

theorem degreeInclusion_evaluate (z : Z U m n j) :
    degreeInclusion L m n j (ordinaryEquiv L m n j (ofCycle U m n j z)) =
      cls U n j (evaluate U m n j z) := degreeInclusion_apply L _

theorem degreeCompatible (h : m ≤ k) (x : Degree U m n j) :
    degreeInclusion L k n j (degreeMap U h n j x) = degreeInclusion L m n j x := by
  obtain ⟨y,rfl⟩ := (ordinaryEquiv L m n j).surjective x
  rw [ordinaryEquiv_transition,degreeInclusion_apply,degreeInclusion_apply,compatible]

theorem degreeColimit (n : ℕ) (j : ℤ) {W : Type v} [AddCommGroup W] [Module K W]
    (f : ∀ m, Degree U m n j →ₗ[K] W)
    (hf : ∀ {m k} (h : m ≤ k) x, f k (degreeMap U h n j x) = f m x) :
    ∃! g : LocalCohomology U n j →ₗ[K] W, ∀ m, g.comp (degreeInclusion L m n j) = f m := by
  let u (m : ℕ) := (f m).comp (ordinaryEquiv L m n j).toLinearMap
  have hu : ∀ {m k} (h : m ≤ k) x, u k (transition U h n j x) = u m x := by
    intro m k h x
    change f k (ordinaryEquiv L k n j (transition U h n j x)) = f m (ordinaryEquiv L m n j x)
    rw [←ordinaryEquiv_transition,hf]
  obtain ⟨g,hg,he⟩ := isColimit U n j u hu
  refine ⟨g,fun m => LinearMap.ext fun x => ?_,fun b hb => he b (fun m => ?_)⟩
  · obtain ⟨y,rfl⟩ := (ordinaryEquiv L m n j).surjective x
    rw [LinearMap.comp_apply,degreeInclusion_apply]
    exact LinearMap.congr_fun (hg m) y
  apply LinearMap.ext
  intro x
  have hy := LinearMap.congr_fun (hb m) (ordinaryEquiv L m n j x)
  rw [LinearMap.comp_apply,degreeInclusion_apply] at hy
  exact hy

end
end CharTwo.Canonical.Direct
