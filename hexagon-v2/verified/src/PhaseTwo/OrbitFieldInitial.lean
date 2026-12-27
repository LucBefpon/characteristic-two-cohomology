import PhaseTwo.OrbitTangent
import PhaseTwo.OrbitFieldCompatible
import CharTwo.ScalarGraded

/-!
# Arbitrary base change of the embedded tangent cone at the identity

The comparison concerns the actual initial ideal and applies to any
closed subscheme of the reduced involution locus.
-/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.Symbol CharTwo.Extension.TangentAndRees Orbit
open CharTwo.ExtensionA204.FaceAndDoubleRees
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L] [CharP L 2]
    {J : Ideal G.Involutions} {J' : Ideal (G.extendField L).Involutions}
    (e : J.map (G.scalarI L) = J')

omit [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] in
theorem maximal_map (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] :
    (Highest.involutionMaximal G).map (G.scalarI L) =
      Highest.involutionMaximal (G.extendField L) := by
  have he : (G.scalarI L).comp (Inversion.restrict G.σ).toRingHom =
      (Inversion.restrict (G.extendField L).σ).toRingHom.comp (Scalar.incl K L A) :=
    RingHom.ext (G.scalarI_restrict L)
  rw [Highest.involutionMaximal,Highest.involutionMaximal,Ideal.map_map,he,← Ideal.map_map]
  exact congrArg _ (by simpa using G.extendField_pow L 1)

omit [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] in
theorem vertex_map : (nZ J).map (Scalar.quotient (G.scalarI L) e) = nZ J' := by
  have he : (Scalar.quotient (G.scalarI L) e).comp (Ideal.Quotient.mk J) =
      (Ideal.Quotient.mk J').comp (G.scalarI L) := rfl
  rw [nZ,nZ,Ideal.map_map,he,← Ideal.map_map,maximal_map]

omit [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] in
theorem vertex_power (n : ℕ) :
    (adic (nZ J) n).map (Scalar.quotient (G.scalarI L) e) = adic (nZ J') n := by
  rw [adic,adic,Ideal.map_pow,vertex_map]

def vertex : Gr (adic (nZ J)) →+* Gr (adic (nZ J')) :=
  Scalar.graded _ (vertex_power e)

omit [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] in
theorem vertex_extends [IsReduced (L ⊗[K] G.Involutions)] :
    Scalar.Extends K L (vertex e) := by
  subst J'
  exact ((G.scalarI_extends L).quotient_map J).graded (vertex_power rfl)

omit [CharP L 2] in
theorem initial_term (s : G.Smooth) (J : Ideal G.Involutions) {n : ℕ} {a : A}
    (ha : a ∈ G.m ^ n) :
    initialMap G J (G.initial s a ha) =
      term (adic (nZ J)) n (Ideal.Quotient.mk J (Inversion.restrict G.σ a)) (by
        change _ ∈ (nZ J)^n
        rw [nZ,Highest.involutionMaximal,← Ideal.map_pow,← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha)) := by
  change gradedQuot (Ideal.Quotient.mkₐ K J) (Highest.involutionMaximal G)
    (Highest.tangentConeMap G (G.initial s a ha)) = _
  rw [Highest.tangentConeMap_initial]
  exact gradedQuot_term _ _ _

theorem vertex_natural (s : G.Smooth) (p : G.Q) :
    vertex e (initialMap G J p) = initialMap (G.extendField L) J' (G.scalarQ L s p) := by
  obtain ⟨z,rfl⟩ := (G.adicIso s).surjective p
  induction z using gr_induction (adic G.m) with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | hom n a ha =>
    rw [G.scalarQ_adicIso,G.scalarAdic_term]
    change vertex e (initialMap G J (G.initial s a ha)) =
      initialMap (G.extendField L) J'
        ((G.extendField L).initial (s.extendField L) _ (G.extend_mem L ha))
    rw [initial_term,initial_term,vertex,Scalar.graded_term]
    apply term_congr _
    exact congrArg (Ideal.Quotient.mk _) (G.scalarI_restrict L a)

include e in
theorem initial_base (s : G.Smooth) [IsReduced (L ⊗[K] G.Involutions)] :
    (RingHom.ker (initialMap G J).toRingHom).map (G.scalarQ L s) =
      RingHom.ker (initialMap (G.extendField L) J').toRingHom :=
  kernel_map (G.scalarQ_extends L s) (vertex_extends e) _ _
    (fun p => (vertex_natural e s p).symm)

end
end PhaseTwo.OrbitField
