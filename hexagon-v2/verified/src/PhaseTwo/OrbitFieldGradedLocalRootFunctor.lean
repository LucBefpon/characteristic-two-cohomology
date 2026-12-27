import PhaseTwo.OrbitFieldGradedLocalRootCriterion

/-! # Canonical composition and automatic equivariance on arbitrary test algebras -/
namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair LineField OrbitField _root_.PhaseTwo.Span
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (f : Forms red I J x)

variable {u u' : (G.Involutions ⧸ J) →ₐ[K] G.Cone ⧸ I}
    {v v' : (G.Cone ⧸ I) →ₐ[K] G.Involutions ⧸ J}

open Algebra.TensorProduct

theorem equivariant_reduced {B C : Type} [CommRing B] [Algebra K B] [CommRing C]
    [Algebra K C] [IsReduced C] (s : G.Smooth) (X : G.AlgebraAction B)
    (Y : G.AlgebraAction C) (a : B →ₐ[K] C)
    (h : ∀ {R : Type} [CommRing R] [Algebra K R] [IsReduced R] (p : C →ₐ[K] R) (g : G.Point R),
      (Y.point p g).comp a = X.point (p.comp a) g) :
    X.Equivariant Y a := by
  let := s.reduced_tensor C
  apply AlgebraAction.equivariant_iff.mpr
  intro b
  rw [← Y.point_universal,← AlgHom.comp_apply,h,AlgebraAction.point_def]
  generalize X.ρ b = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add,hs,ht,map_add]
  | tmul x b =>
    rw [productMap_apply_tmul,Algebra.TensorProduct.map_tmul]
    change (a x ⊗ₜ[K] (1 : A)) * ((1 : C) ⊗ₜ[K] b) = a x ⊗ₜ[K] b
    rw [tmul_mul_tmul,mul_one,one_mul]

theorem Exponential.rational (hu : Exponential red u) :
    f.group.presentation.action.Equivariant f.cone.presentation.action u := by
  let := f.cone.prime
  let : IsDomain (G.Cone ⧸ I) := Ideal.Quotient.isDomain _
  apply equivariant_reduced red.smooth
  intro R _ _ _ p g
  have h : Paired red (p.comp (Presentation.restriction K I))
      ((p.comp u).comp (Presentation.restriction K J)) := Paired.map hu p
  have hg := h.act g
  rw [← f.cone.presentation.equivariant,← f.group.presentation.equivariant] at hg
  apply AlgHom.ext
  intro b
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K J b
  exact DFunLike.congr_fun ((Paired.map hu _).right hg) b

theorem Logarithm.rational (hv : Logarithm red v) :
    f.cone.presentation.action.Equivariant f.group.presentation.action v := by
  let := f.group.prime
  let : IsDomain (G.Involutions ⧸ J) := Ideal.Quotient.isDomain _
  apply equivariant_reduced red.smooth
  intro R _ _ _ q g
  have h : Paired red ((q.comp v).comp (Presentation.restriction K I))
      (q.comp (Presentation.restriction K J)) := Paired.map hv q
  have hg := h.act g
  rw [← f.cone.presentation.equivariant,← f.group.presentation.equivariant] at hg
  apply AlgHom.ext
  intro a
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
  exact DFunLike.congr_fun ((Paired.map hv _).left hg) a

theorem Integrates.rational {e : (G.Involutions ⧸ J) ≃ₐ[K] G.Cone ⧸ I} (he : Integrates red e) :
    RationalIso f.group.presentation.action f.cone.presentation.action e :=
  rationalIso_of_equivariant (Exponential.rational f he)

theorem Exponential.compose (hu : Exponential red u) (hv : Logarithm red v) (hi : I.IsPrime) :
    u.comp v = AlgHom.id K (G.Cone ⧸ I) := by
  let : IsDomain (G.Cone ⧸ I) := Ideal.Quotient.isDomain _
  apply AlgHom.ext
  intro a
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
  exact DFunLike.congr_fun ((Paired.map hv u).left hu) a

theorem Logarithm.compose (hv : Logarithm red v) (hu : Exponential red u) (hj : J.IsPrime) :
    v.comp u = AlgHom.id K (G.Involutions ⧸ J) := by
  let : IsDomain (G.Involutions ⧸ J) := Ideal.Quotient.isDomain _
  apply AlgHom.ext
  intro b
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K J b
  exact DFunLike.congr_fun ((Paired.map hu v).right hv) b

theorem Integrates.log {e : (G.Involutions ⧸ J) ≃ₐ[K] G.Cone ⧸ I} (he : Integrates red e) :
    Logarithm red e.symm.toAlgHom := by
  intro a
  change e.symm _ = _
  exact e.symm_apply_eq.mpr (he a)

include f in
theorem integration_iff_both :
    (∃! e : (G.Involutions ⧸ J) ≃ₐ[K] G.Cone ⧸ I, Integrates red e) ↔
    (∃! u : (G.Involutions ⧸ J) →ₐ[K] G.Cone ⧸ I, Exponential red u) ∧
    (∃! v : (G.Cone ⧸ I) →ₐ[K] G.Involutions ⧸ J, Logarithm red v) := by
  constructor
  · rintro ⟨e,he,_⟩
    exact ⟨⟨e.toAlgHom,he,fun _ h => h.unique he f.cone.prime⟩,
      ⟨e.symm.toAlgHom,he.log,fun _ h => h.unique he.log f.group.prime⟩⟩
  rintro ⟨⟨u,hu,_⟩,⟨v,hv,_⟩⟩
  let e := AlgEquiv.ofAlgHom u v (hu.compose hv f.cone.prime) (hv.compose hu f.group.prime)
  exact ⟨e,hu,fun _ h => h.unique hu f.cone.prime⟩

end
end PhaseTwo.OrbitFieldGradedLocal
