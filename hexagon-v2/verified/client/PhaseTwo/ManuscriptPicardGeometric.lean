import PhaseTwo.ManuscriptPicardSeparation

/-!
# The image and perfectness assertions for a finite cover of the derived group

Here the base field is algebraically closed. All structure conditions refer
to the geometric point group, except finiteness of the morphism.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

structure DerivedImage (π : H.Hom G) : Prop where
  derived : (π.point (R := K)).range = _root_.commutator (G.Point K)
  product : _root_.commutator (G.Point K) ⊔ Subgroup.center (G.Point K) = ⊤
  torus : ∃ (r : ℕ) (T : G.Torus r), Subgroup.center (G.Point K) ≤ T.τ.range

theorem DerivedImage.perfect (h : DerivedImage π) :
    _root_.commutator ((π.point (R := K)).range) = ⊤ :=
  DerivedCover.perfect_image _ (π.point (R := K)).range.subtype_injective
    (by rw [Subgroup.range_subtype,h.derived])
    (by rw [Subgroup.range_subtype,h.derived,h.product])

variable [Algebra.FiniteType K B] [IsAlgClosed K]

theorem lift_point_finite (hf : π.pull.toRingHom.Finite) (x : G.Point K)
    (hx : RingHom.ker π.pull ≤ RingHom.ker x.eval) :
    ∃ y : H.Point K, π.point y = x := by
  let : Algebra A B := π.pull.toRingHom.toAlgebra
  let : Module.Finite A B := hf
  let := Algebra.IsIntegral.of_finite A B
  let M := RingHom.ker x.eval
  have hM : M.IsMaximal := RingHom.ker_isMaximal_of_surjective x.eval.toRingHom
    (fun k => ⟨algebraMap K A k,x.eval.commutes k⟩)
  obtain ⟨Q,_,_,ho⟩ := Ideal.exists_ideal_over_prime_of_isIntegral M (⊥ : Ideal B)
    (show Ideal.comap (algebraMap A B) ⊥ ≤ M from fun _ h => hx h)
  have hQ : Q.IsMaximal := Ideal.IsIntegral.isMaximal_of_isMaximal_under (R := A) Q
    (by rw [ho];exact hM)
  obtain ⟨f,hf⟩ := Vertex.maximal_character K Q
  refine ⟨⟨f⟩,Point.ext (AlgHom.ext fun a => ?_)⟩
  have h : a - algebraMap K A (x.eval a) ∈ M := by
    rw [RingHom.mem_ker,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
  rw [← ho] at h
  change π.pull (a - algebraMap K A (x.eval a)) ∈ Q at h
  rw [← hf,RingHom.mem_ker,map_sub,map_sub,AlgHom.commutes,AlgHom.commutes,
    Algebra.algebraMap_self_apply,sub_eq_zero] at h
  exact h

theorem DerivedImage.image [Algebra.FiniteType K A] [IsDomain A] (d : DerivedImage π)
    (hf : π.pull.toRingHom.Finite) (x : G.Point K)
    (hx : ∀ χ : G.NaturalCharacter, χ.hom K x = 1) : ∃ y : H.Point K, π.point y = x := by
  obtain ⟨r,T,hT⟩ := d.torus
  have ht : T.τ.range ⊔ (π.point (R := K)).range = ⊤ := by
    rw [sup_comm,d.derived]
    exact top_unique (d.product.symm.le.trans (sup_le_sup_left hT _))
  let : (π.point (R := K)).range.Normal := by rw [d.derived];infer_instance
  apply lift_point_finite hf
  intro a ha
  apply FlagImage.separation ht d.perfect hx
  rintro _ ⟨g,rfl⟩
  change g.eval (π.pull a) = 0
  rw [show π.pull a = 0 from ha,map_zero]

end PhaseTwo.ManuscriptPicard.Unipotent
