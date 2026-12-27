import PhaseTwo.OrbitFieldMarkedPairGround
import PhaseTwo.LineFieldJoin

/-! A full coefficient descent criterion for a line from its values in an extension. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.Rigidity CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector
open CharTwo.Extension.FixedVectorOrbit CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] (red : G.Reductive) {F : (G.extendField L).Flag}
    {σ : (splitTorus K F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
variable {B : Type} [CommRing B] [Algebra L B] [Algebra.FiniteType L B]
    {H : AffineGroup L B} {P : H.Flag} {d : F.Data} {b : P.Data}
    {e : P.P ≃ₗ[ℤ] F.P} {ι : H.Hom (G.extendField L)}

omit [IsAlgClosed L] in
theorem scale_extend (p : Null G) (z : K) :
    extendNull red L (scale p z) = scale (extendNull red L p) (algebraMap K L z) := by
  apply Subtype.ext
  rw [vector_null]
  change KernelField.vector L (z • p.val) = algebraMap K L z • (extendNull red L p).val
  rw [vector_null]
  apply KernelField.vector_ext L
  intro y
  change (KernelField.vector L (z • p.val)).val.lin ((1 : L) ⊗ₜ[K] y) =
    algebraMap K L z * (KernelField.vector L p.val).val.lin ((1 : L) ⊗ₜ[K] y)
  rw [KernelField.vector_eval,KernelField.vector_eval,← map_mul]
  rfl

theorem of_exp_value (p : Null G) {q : G.Point K}
    (hq : (expPoint (red.extendField L) (extendNull red L p)).val = extendPoint L q) :
    ∃ h : q^2 = 1, Pair red p ⟨q,h⟩ := by
  have he : IsConj (expPoint (red.extendField L) (extendNull red L p)).val (extendPoint L q) :=
    hq ▸ IsConj.refl _
  obtain ⟨h,_⟩ := group_rep red he
  exact ⟨h,(pair_extend L red p ⟨q,h⟩).mp ((pair_closed _ _ _).mpr (Subtype.ext hq))⟩

theorem of_exp_values (p : Null G)
    (hv : ∀ z : K, ∃ q : G.Point K,
      (expPoint (red.extendField L) (scale (extendNull red L p) (algebraMap K L z))).val =
        extendPoint L q) :
    ∃! φ, Canonical red p φ := by
  apply (all_points_iff red p).mp
  intro z
  obtain ⟨q,hq⟩ := hv z
  rw [← scale_extend] at hq
  obtain ⟨h,hpair⟩ := of_exp_value red (scale p z) hq
  exact ⟨involutionEval q h,hpair,fun _ hy => hy.right hpair⟩

end
end PhaseTwo.OrbitFieldMarkedPair
