import PhaseTwo.DerivedCoverCenterScalar

/-!
# Semisimplicity via the scheme center and geometric perfectness
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open scoped TensorProduct

/-- A connected reductive group with finite scheme center. The test
defining the center runs over all coefficient algebras and extensions. -/
structure Semisimple (G : AffineGroup K A) : Prop where
  reductive : G.Reductive
  finite : Module.Finite K (SchemeCenter.equations G).Coord

variable {L : Type} [Field L] [Algebra K L]

theorem Semisimple.extendField (h : Semisimple G) (L : Type) [Field L] [Algebra K L] :
    Semisimple (G.extendField L) := by
  let := h.finite
  obtain ⟨e,_⟩ := SchemeCenter.base_change L G
  exact ⟨h.reductive.extendField L,Module.Finite.equiv e.coordinates.symm.toLinearEquiv⟩

theorem Semisimple.descend [Algebra.IsAlgebraic K L] (h : Semisimple (G.extendField L)) :
    Semisimple G :=
  ⟨Reductive.descend h.reductive,SchemeCenter.finite_descend L h.finite⟩

theorem finite_scheme_points (G : AffineGroup K A) [Module.Finite K A] :
    Finite (G.Point K) := by
  let := IsArtinianRing.of_finite K A
  let i : G.Point K → MaximalSpectrum A := fun x =>
    ⟨RingHom.ker x.eval,RingHom.ker_isMaximal_of_surjective x.eval
      (fun k => ⟨algebraMap K A k,x.eval.commutes k⟩)⟩
  apply Finite.of_injective i
  intro x y h
  have hxy : RingHom.ker x.eval = RingHom.ker y.eval := congrArg MaximalSpectrum.asIdeal h
  apply Point.ext
  apply AlgHom.ext
  intro a
  have hz : a - algebraMap K A (x.eval a) ∈ RingHom.ker x.eval := by
    rw [RingHom.mem_ker,map_sub,x.eval.commutes,Algebra.algebraMap_self_apply,sub_self]
  rw [hxy,RingHom.mem_ker,map_sub,y.eval.commutes,Algebra.algebraMap_self_apply] at hz
  exact (sub_eq_zero.mp hz).symm

theorem Semisimple.center_points (h : Semisimple G) :
    Finite (SchemeCenter.points G K) := by
  let U := SchemeCenter.equations G
  let := h.finite
  let := finite_scheme_points U.scheme
  rw [← SchemeCenter.range]
  exact Finite.of_surjective (U.incl.point (R := K)).rangeRestrict (MonoidHom.rangeRestrict_surjective _)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem Semisimple.perfect (h : Semisimple G) : _root_.commutator (G.Point K) = ⊤ := by
  let H := _root_.commutator (G.Point K)
  have hf := h.center_points
  rw [SchemeCenter.geometric_points (G.separating_of_smooth h.reductive.smooth)] at hf
  let p : Subgroup.center (G.Point K) → G.Point K ⧸ H := fun x => QuotientGroup.mk x.val
  have he : Function.Surjective p := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨c,hc,g,hg,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
      (show x ∈ Subgroup.center (G.Point K) ⊔ _root_.commutator (G.Point K) by
        rw [sup_comm,Derived.center_generate h.reductive]; exact Subgroup.mem_top _)
    exact ⟨⟨c,hc⟩,(QuotientGroup.mk_mul_of_mem c hg).symm⟩
  let := Finite.of_surjective _ he
  exact Cover.no_finite_index (Cover.no_finite h.reductive) H

theorem semisimple_of_perfect (red : G.Reductive) (hp : _root_.commutator (G.Point K) = ⊤) :
    Semisimple G := by
  let U := SchemeCenter.equations G
  let V := centerEquations (G.separating_of_smooth red.smooth)
  have h (R : Type) [CommRing R] [Algebra K R] :
      (U.incl.point (R := R)).range = (V.incl.point (R := R)).range := by
    rw [U.range,V.range]
    exact SchemeCenter.geometric_points (G.separating_of_smooth red.smooth) R
  obtain ⟨u,v,_,_,hl,hr⟩ := U.immersion.unique_of_range V.immersion h
  let e : U.scheme.Isomorphism V.scheme := ⟨u,v,hl,hr⟩
  let := center_finite red hp
  exact ⟨red,Module.Finite.equiv e.coordinates.toLinearEquiv⟩

end
end PhaseTwo.DerivedCover

