import PhaseTwo.SquarePairRegular
import PhaseTwo.OrbitFieldPair
import PhaseTwo.OrbitFieldAction
import PhaseTwo.OrbitFieldGradedLocalNilMarks

/-! # Restricting a ground integration isomorphism to every pair of closure forms -/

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

def Integrates (red : G.Reductive) {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (e : (G.Involutions ⧸ J) ≃ₐ[K] G.Cone ⧸ I) : Prop :=
  Paired red (Ideal.Quotient.mkₐ K I) (e.toAlgHom.comp (Ideal.Quotient.mkₐ K J))

variable {e e' : (G.Involutions ⧸ J) ≃ₐ[K] G.Cone ⧸ I}

theorem Integrates.unique (he : Integrates red e) (he' : Integrates red e')
    (hp : I.IsPrime) : e = e' := by
  have : IsDomain (G.Cone ⧸ I) := Ideal.Quotient.isDomain _
  apply AlgEquiv.ext
  intro b
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K J b
  exact DFunLike.congr_fun (Paired.right he he') b

theorem Integrates.marks (he : Integrates red e)
    {R : Type} [CommRing R] [Algebra K R] [IsReduced R]
    {p : (G.Cone ⧸ I) →ₐ[K] R} {q : (G.Involutions ⧸ J) →ₐ[K] R} :
    Paired red (p.comp (Ideal.Quotient.mkₐ K I)) (q.comp (Ideal.Quotient.mkₐ K J)) ↔
      p.comp e.toAlgHom = q := by
  refine ⟨fun h => ?_,fun h => h ▸ Paired.map he p⟩
  apply AlgHom.ext
  intro b
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K J b
  exact DFunLike.congr_fun ((Paired.map he p).right h) b

variable {v : G.Involutions ≃ₐ[K] G.Cone}
    (hv : Paired red (AlgHom.id K G.Cone) v.toAlgHom)

include f hv in
theorem maps_ideals : I = J.map (v : G.Involutions →+* G.Cone) := by
  ext a
  obtain ⟨b,rfl⟩ := v.surjective a
  rw [Ideal.mem_map_iff_of_surjective (v : G.Involutions →+* G.Cone) v.surjective]
  have hh : forward red b = (v b)^2 := hv.forward_eq b
  rw [← show (forward red b ∈ I ↔ v b ∈ I) from
    hh ▸ (show (v b)^2 ∈ I ↔ v b ∈ I from
      ⟨fun h => f.cone.prime.isRadical ⟨2,h⟩,fun h => I.pow_mem_of_mem h 2 (by decide)⟩),
    f.forward_mem]
  exact ⟨fun h => ⟨b,h,rfl⟩,fun ⟨c,hc,he⟩ => v.injective he ▸ hc⟩

def closureEquiv : (G.Involutions ⧸ J) ≃ₐ[K] G.Cone ⧸ I :=
  Ideal.quotientEquivAlg J I v (maps_ideals f hv)

theorem closureEquiv_apply (b : G.Involutions) :
    closureEquiv f hv (Ideal.Quotient.mk J b) = Ideal.Quotient.mk I (v b) := rfl

theorem closureEquiv_integrates : Integrates red (closureEquiv f hv) :=
  Paired.map hv (Ideal.Quotient.mkₐ K I)

theorem closureEquiv_rational :
    RationalIso f.group.presentation.action f.cone.presentation.action (closureEquiv f hv) := by
  have ht := ((integration_iff red L).mpr hv).1
  apply rationalIso_of_equivariant
  exact descend_equiv f.group.presentation.equivariant
    (equiv_comp ht.forward f.cone.presentation.equivariant)
    (Ideal.Quotient.mkₐ_surjective K J) (closureEquiv_apply f hv)

include f in
theorem integration (ha : DerivedCover.Absolute red) :
    ∃! e : (G.Involutions ⧸ J) ≃ₐ[K] G.Cone ⧸ I, Integrates red e ∧
      RationalIso f.group.presentation.action f.cone.presentation.action e := by
  obtain ⟨v,hv,_⟩ := pair_iso red ha
  exact ⟨closureEquiv f hv,⟨closureEquiv_integrates f hv,closureEquiv_rational f hv⟩,
    fun _ he => he.1.unique (closureEquiv_integrates f hv) f.cone.prime⟩

end
end PhaseTwo.OrbitFieldGradedLocal
