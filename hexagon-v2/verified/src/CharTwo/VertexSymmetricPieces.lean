import CharTwo.VertexSymmetricGrading
import CharTwo.VertexSymmetricNatural
import CharTwo.ConeGrading

/-!
# Internal gradings on the restricted cone and the cup product

The cone argument uses homogeneous projection on the radical. Neither
reductivity nor injectivity of the cohomology evaluation is assumed.
-/

namespace CharTwo.AffineGroup.Cochains
open MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    [CommRing R] [Algebra K R] (U : G.Cochains R)

/-- The comparison with the normalized cup cohomology algebra. -/
def fromCup : G.H ≃ₐ[K] U.D.H := G.comparison.trans U.fromCohomology

theorem fromCup_mem (q : ℕ) (x : G.H) : U.fromCup x ∈ U.degree q ↔ x ∈ G.Hq q :=
  (U.fromCohomology_mem q _).trans (G.comparison_mem_iff q _)

theorem fromCup_eval (x : G.H) : U.D.eval (U.fromCup x) = U.fromCone (G.evalH x) := by
  rw [G.evalH_compare]
  exact (U.fromCone_eval _).symm

section
omit [CharP K 2] [Algebra.FiniteType K A]
private theorem graded_transfer {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    (e : B ≃ₐ[K] C) (P : ℕ → Submodule K B) (Q : ℕ → Submodule K C)
    (hi : iSupIndep P) (ht : iSup P = ⊤) (he : ∀ q x, e x ∈ Q q ↔ x ∈ P q) :
    DirectSum.IsInternal Q := by
  have h : ∀ q, (P q).map e.toLinearMap = Q q := by
    intro q
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [he]
    exact ⟨fun ⟨z,hz,hzx⟩ => e.injective hzx ▸ hz,fun hx => ⟨x,hx,rfl⟩⟩
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · have h' := iSupIndep.map_orderIso (Submodule.orderIsoMapComap e.toLinearEquiv) hi
    have eq : Submodule.orderIsoMapComap e.toLinearEquiv ∘ P = Q := funext h
    rwa [eq] at h'
  · have eq : (fun n => (P n).map e.toLinearMap) = Q := funext h
    rw [← eq, ← Submodule.map_iSup, ht,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
end

theorem degree_internal : DirectSum.IsInternal U.degree :=
  graded_transfer U.fromCup G.Hq U.degree G.Hq_independent G.Hq_exhaustive U.fromCup_mem

@[instance_reducible] def cohomologyGrading : GradedAlgebra U.degree where
  one_mem := U.D.mem_piece.mpr ⟨1,by
    change (1 : R) ∈ U.part 0
    simpa only [map_one] using U.scalar_mem 1,map_one _⟩
  mul_mem := by
    intro i j x y hx hy
    obtain ⟨z,hz,rfl⟩ := U.D.mem_piece.mp hx
    obtain ⟨w,hw,rfl⟩ := U.D.mem_piece.mp hy
    exact U.D.mem_piece.mpr ⟨z*w,U.mul_mem hz hw,map_mul _ _ _⟩
  toDecomposition := DirectSum.IsInternal.chooseDecomposition _ U.degree_internal

private theorem coneIndependent (G : AffineGroup K A) : iSupIndep G.coneDegree := by
  rw [iSupIndep_def]
  intro i
  let P := homogeneousSubmodule G.Index K
  have hle : (⨆ j, ⨆ (_ : j ≠ i), P j) ≤ LinearMap.ker (homogeneousComponent i) := by
    refine iSup_le fun j => iSup_le fun h x hx => LinearMap.mem_ker.mpr ?_
    rw [homogeneousComponent_of_mem hx, ite_eq_right h.symm]
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨x,hx,rfl⟩ hy
  change G.polyD.restrict.toLinearMap x ∈ ⨆ j, ⨆ (_ : j ≠ i),
    (P j).map G.polyD.restrict.toLinearMap at hy
  simp_rw [← Submodule.map_iSup] at hy
  obtain ⟨y,hy,he⟩ := hy
  have h := Differential.restrict_component G.model.quadratic he (i : ℤ)
  rw [Vertex.component_nat,LinearMap.mem_ker.mp (hle hy),
    homogeneousComponent_of_mem hx, ite_eq_left rfl,map_zero] at h
  exact h.symm

private theorem coneExhaustive (G : AffineGroup K A) : iSup G.coneDegree = ⊤ := by
  have h : (⨆ q, homogeneousSubmodule G.Index K q) = ⊤ := by
    simp_rw [← G.polynomial_part]
    exact G.polynomialModel.part_exhaustive
  change (⨆ q, (homogeneousSubmodule G.Index K q).map G.polyD.restrict.toLinearMap) = ⊤
  rw [← Submodule.map_iSup,h,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr G.polyD.restrict_surjective

theorem coneDegree_internal : DirectSum.IsInternal U.coneDegree :=
  graded_transfer U.fromCone G.coneDegree U.coneDegree (coneIndependent G)
    (coneExhaustive G) U.fromCone_mem

@[instance_reducible] def coneGrading : GradedAlgebra U.coneDegree where
  one_mem := ⟨1,by change (1 : R) ∈ U.part 0; simpa only [map_one] using U.scalar_mem 1, map_one U.D.restrict⟩
  mul_mem := by
    rintro i j _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y,U.mul_mem hx hy,map_mul U.D.restrict _ _⟩
  toDecomposition := DirectSum.IsInternal.chooseDecomposition _ U.coneDegree_internal

theorem eval_degree {q : ℕ} {x : U.D.H} (hx : x ∈ U.degree q) :
    U.D.eval x ∈ U.coneDegree q := by
  obtain ⟨z,hz,rfl⟩ := U.D.mem_piece.mp hx
  exact ⟨z.val,hz,rfl⟩

theorem component_agree (q : ℕ) (x : G.Q) :
    U.component q (U.fromQ x) = U.fromQ (homogeneousComponent q x) := by
  apply G.polynomialModel.part_induction (p := fun y =>
    U.component q (U.fromQ y) = U.fromQ (homogeneousComponent q y)) x
  · intro j y hy
    have h := (G.polynomialModel.change_mem U).mpr hy
    rw [G.polynomial_part] at hy
    rw [U.component_part q h, homogeneousComponent_of_mem hy]
    split
    · rfl
    · exact (map_zero _).symm
  · intro y z hy hz
    rw [map_add,map_add,hy,hz,map_add,map_add]

end
end CharTwo.AffineGroup.Cochains
