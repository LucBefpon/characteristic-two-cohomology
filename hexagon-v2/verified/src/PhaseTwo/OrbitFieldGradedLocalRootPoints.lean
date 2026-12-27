import PhaseTwo.OrbitFieldGradedLocalRootDescent
import PhaseTwo.OrbitFieldChainDetect

/-! # Testing a morphism by the prescribed correspondence on geometric points -/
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

variable (M : Type) [Field M] [Algebra K M] [CharP M 2]

open OrbitFieldChain

theorem Exponential.evaluation (hu : Exponential red u)
    {R : Type} [CommRing R] [Algebra K R] [IsReduced R]
    {p : (G.Cone ⧸ I) →ₐ[K] R} {q : G.Involutions →ₐ[K] R} :
    Paired red (p.comp (Ideal.Quotient.mkₐ K I)) q ↔
      (p.comp u).comp (Ideal.Quotient.mkₐ K J) = q :=
  ⟨fun h => (Paired.map hu p).right h,fun he => he ▸ Paired.map hu p⟩

theorem Logarithm.evaluation (hv : Logarithm red v)
    {R : Type} [CommRing R] [Algebra K R] [IsReduced R]
    {p : G.Cone →ₐ[K] R} {q : (G.Involutions ⧸ J) →ₐ[K] R} :
    Paired red p (q.comp (Ideal.Quotient.mkₐ K J)) ↔
      (q.comp v).comp (Ideal.Quotient.mkₐ K I) = p :=
  ⟨fun h => (Paired.map hv q).left h,fun he => he ▸ Paired.map hv q⟩

def PointIntegration [IsAlgClosed K] (red : G.Reductive)
    (u : (G.Involutions ⧸ J) →ₐ[K] G.Cone ⧸ I) : Prop :=
  ∀ (z : Null G) (p : (G.Cone ⧸ I) →ₐ[K] K),
    p.comp (Ideal.Quotient.mkₐ K I) = atNull z →
      (p.comp u).comp (Ideal.Quotient.mkₐ K J) = atE red z

theorem point_integration_iff [IsAlgClosed K] (hi : I.IsPrime) :
    PointIntegration red u ↔ Exponential red u := by
  let : IsDomain (G.Cone ⧸ I) := Ideal.Quotient.isDomain _
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  constructor
  · intro h a
    apply detect (K := K) (L := K)
    intro p
    obtain ⟨z,hz⟩ := (nullPoints G).surjective (p.comp (Ideal.Quotient.mkₐ K I))
    have he : p.comp (Ideal.Quotient.mkₐ K I) = atNull z := hz.symm
    exact (DFunLike.congr_fun he (onCone red a)).trans
      (((exponential red z) a).trans (DFunLike.congr_fun (h z p he) (onGroup red a)).symm)
  intro h z p he
  exact h.evaluation.mp (he ▸ exponential red z)

include f in
theorem geometric_integration_iff [IsAlgClosed M] :
    (∃ e : ((G.extendField M).Involutions ⧸ (J.map (G.scalarI M))) ≃ₐ[M]
      ((G.extendField M).Cone ⧸ (I.map (G.scalarCone M red.smooth))),
        PointIntegration (red.extendField M) e.toAlgHom) ↔
    ∃! e : (G.Involutions ⧸ J) ≃ₐ[K] G.Cone ⧸ I, Integrates red e := by
  rw [← integration_change_iff f M]
  obtain ⟨_,g⟩ := extended_forms f M
  constructor
  · rintro ⟨e,he⟩
    have h : Integrates (red.extendField M) e := (point_integration_iff g.cone.prime).mp he
    exact ⟨e,h,fun _ h' => h'.unique h g.cone.prime⟩
  rintro ⟨e,he,_⟩
  exact ⟨e,(point_integration_iff g.cone.prime).mpr he⟩

end
end PhaseTwo.OrbitFieldGradedLocal
