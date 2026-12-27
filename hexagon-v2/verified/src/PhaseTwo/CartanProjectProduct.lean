import PhaseTwo.CartanProject
import PhaseTwo.UpperFieldValues
import CharTwo.FlagComparison

/-! # Nonvanishing and multiplication of the rational columns -/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {d : F.Data}
    {R : Type} [CommRing R] [Algebra K R]
    {X : G.frobeniusTwist.AlgebraAction R}
    {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
    (p : Isomorphism d X J P)

theorem of_single (i : d.Λ) (x : (family d).space i) :
    project p i (p.equiv.symm ((family d).incl i x)) = p.equiv.symm ((family d).incl i x) := by
  apply p.equiv.injective
  rw [equiv_project,p.equiv.apply_symm_apply,IndexedAlgebra.component_incl]

theorem product (i j : d.Λ) (x y : R) :
    project p (i+j) (project p i x * project p j y) = project p i x * project p j y := by
  apply p.equiv.injective
  rw [equiv_project,map_mul,equiv_project,equiv_project,IndexedAlgebra.incl_mul,
    IndexedAlgebra.component_incl]

variable [Algebra.FiniteType K A] (red : G.Reductive)
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist} (hs : UpperField.Matches F σ)
include red hs

open GroundFiltration

theorem section_nonzero (i : d.Λ) :
    ∃ x : (family d).space i, evaluate G L x.val 1 ≠ 0 := by
  obtain ⟨r,hr⟩ := root_structure L _ (red.extendField L) F d
  let t := (r.sectionData hr (red.extendField L)).normalized i
  obtain ⟨z,hz⟩ := UpperField.values_surjective red d hs i.val t.f
  by_contra! hc
  have hall (w : L ⊗[K] induced d i.val) : values d i.val w 1 = 0 := by
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,Pi.add_apply,hx,hy,add_zero]
    | tmul c x =>
      rw [values,LinearMap.comp_apply,LinearMap.baseChange_tmul,← Scalar.smul_one,
        map_smul,Pi.smul_apply]
      exact (congrArg (fun y : L => c • y) (hc x)).trans (smul_zero c)
  have h := hz 1
  rw [hall,t.norm,one_pow] at h
  exact zero_ne_one h

theorem product_nonzero (i j : d.Λ) :
    ∃ x y, project p i x * project p j y ≠ 0 := by
  obtain ⟨u,hu⟩ := section_nonzero red hs i
  obtain ⟨v,hv⟩ := section_nonzero red hs j
  refine ⟨p.equiv.symm ((family d).incl i u),p.equiv.symm ((family d).incl j v),?_⟩
  rw [of_single,of_single]
  intro h
  have hw := congrArg (fun z => (family d).component (i+j) (p.equiv z)) h
  simp only [map_mul,AlgEquiv.apply_symm_apply,IndexedAlgebra.incl_mul,
    IndexedAlgebra.component_incl,map_zero] at hw
  have hz : u.val * v.val = 0 := congrArg Subtype.val hw
  apply mul_ne_zero hu hv
  rw [← Pi.mul_apply,← map_mul,hz,map_zero,Pi.zero_apply]

theorem nonzero (i : d.Λ) : project p i ≠ 0 := by
  obtain ⟨x,y,h⟩ := product_nonzero p red hs i i
  intro he
  exact h (by rw [he,LinearMap.zero_apply,zero_mul])

end
end PhaseTwo.WeightBlock
