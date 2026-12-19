import CharTwo.ScalarOrbit
import CharTwo.CascadePath
import CharTwo.TorusFlags

/-!
# The zero-root case for geometric reducedness

For a torus both reduced schemes over the geometric field have scalar
coordinate algebras. The constant arc at the identity detects all their
functions and is transportable with the field itself as parameter algebra.
-/
namespace CharTwo.Scalar
open AffineGroup Polynomial
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)

def constantArc [Infinite K] : G.Arc K :=
  (1 : G.Point K[X]).toArc (map_one _) (fun t => by rw [map_one,inv_one])

theorem constant_conjugated [Infinite K] (x : G.Point K) :
    (constantArc G).conjugated x = 1 := by
  have he : (constantArc G).over K = 1 :=
    map_one (Point.extend (G := G) (mapAlgHom (Algebra.ofId K K)))
  rw [Arc.conjugated,he,mul_one,mul_inv_cancel]

variable (L : Type) [Field L] [Algebra K L]

theorem constant_transportable [Infinite L] :
    Transportable (G := G) (constantArc (G.extendField L)) := by
  intro R _ _ _ _ _ g _ x
  refine ⟨L,inferInstance,inferInstance,inferInstance,
    constantArc (G.extendField L),Algebra.ofId L R,?_⟩
  intro a
  rw [constant_conjugated]
  change mapAlgHom (Algebra.ofId L R) ((1 : (G.extendField L).Point L[X]).eval _) = _
  rw [Point.one_eval,G.extendField_ε,Polynomial.algebraMap_eq]
  change (C (algebraMap K L (G.ε a))).map (algebraMap L R) =
    (C (algebraMap K L (G.ε a))).map g.toRingHom
  rw [map_C,map_C,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,g.commutes,
    ← IsScalarTower.algebraMap_apply]

private theorem scalar_detect {B C D : Type} [CommRing B] [Algebra K B] [CommRing C]
    [Algebra K C] [IsReduced C] [CommRing D] [Algebra K D] [Nontrivial D]
    [CharP K 2] [IsAlgClosed K] (f : B →ₐ[K] C)
    (hf : Function.Surjective (algebraMap K B)) (hs : ∀ x : C, ∃ y, f y = x^2)
    (p : C →ₐ[K] D) : Function.Injective p := by
  intro a b hab
  obtain ⟨x,rfl⟩ := scalar_squares f hf hs a
  obtain ⟨y,rfl⟩ := scalar_squares f hf hs b
  obtain ⟨u,rfl⟩ := hf x
  obtain ⟨v,rfl⟩ := hf y
  rw [f.commutes,f.commutes,p.commutes,p.commutes] at hab
  rw [(algebraMap K D).injective hab]

variable [CharP K 2] [CharP L 2] [IsAlgClosed L] [Normal K L] [Algebra.FiniteType K A]

theorem torus_reduced (s : G.Smooth) {F : (G.extendField L).Flag} (ht : F.Toral) :
    IsReduced (L ⊗[K] G.Cone) ∧ IsReduced (L ⊗[K] G.Involutions) := by
  let J := G.extendField L
  let := Smooth.reduced (G := J) (s.extendField L)
  let : Nontrivial (L ⊗[K] A) := J.ε.toRingHom.domain_nontrivial
  let : IsReduced J.Cone := J.polyD.cone_reduced
  let : IsReduced J.Involutions := Inversion.locus_reduced J.σ
  have sep := J.separating_of_reduced
  exact (constant_transportable G L).reduced s
    (scalar_detect J.evalH (F.T.cup_scalar ht sep) J.evalH_squares _)
    (scalar_detect J.evalT (F.T.tate_scalar ht sep) J.evalT_squares _)

end
end CharTwo.Scalar
