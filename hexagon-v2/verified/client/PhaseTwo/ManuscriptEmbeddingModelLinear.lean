import PhaseTwo.ManuscriptEmbeddingModelHomogeneous

/-!
# Transport of dehomogenized functions by the rational action
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable {W M : Type} [CommRing W] [Algebra K W] [AddCommGroup M] [Module K M]
    (U : SymmetricModel K M W) (B : G.Representation M)

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {T : Subalgebra K E} {u : M →ₗ[K] T} {v : M}

/-- Transformations on the standard open are given by projective ratios.
Clearing the denominator makes sense in the common function field. -/
def Ratios (X : G.AlgebraAction R) (B : G.Representation M)
    (u : M →ₗ[K] T) (v : M) : Prop :=
  ∀ g : G.Point K, ∀ m, translate X E g (u m) * (u (B.onPoints g v) : E) =
    (u (B.onPoints g m) : E)

theorem transformation {V : G.AlgebraAction W} {B : G.Representation M} (g : G.Point K)
    (hV : ∀ g m, V.act g (U.linear m) = U.linear (B.onPoints g m))
    (h : Ratios X B u v) :
    (weighted ((translate X E g).comp T.val) (u (B.onPoints g v))).comp (homogeneous U u) =
      (Polynomial.mapAlgHom T.val).comp ((homogeneous U u).comp (V.act g)) := by
  apply U.hom_ext
  intro m
  rw [AlgHom.comp_apply,AlgHom.comp_apply,AlgHom.comp_apply,hV,homogeneous_linear,
    homogeneous_linear,← pow_one (Polynomial.X : Polynomial T),weighted_monomial,
    pow_one,pow_one,pow_one,Polynomial.coe_mapAlgHom,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_X]
  exact congrArg (fun x : E => Polynomial.C x * Polynomial.X) (h g m)

theorem transformation_coeff {V : G.AlgebraAction W} {B : G.Representation M}
    (hV : ∀ g m, V.act g (U.linear m) = U.linear (B.onPoints g m))
    (h : Ratios X B u v) (g : G.Point K) (w : W) (i : ℕ) :
    translate X E g ((homogeneous U u w).coeff i) * (u (B.onPoints g v) : E)^i =
      ((homogeneous U u (V.act g w)).coeff i : E) := by
  have he := DFunLike.congr_fun (transformation U g hV h) w
  have hl := congrArg (fun f : Polynomial E => f.coeff i) he
  dsimp only [AlgHom.comp_apply] at hl
  rw [weighted_coeff,Polynomial.coe_mapAlgHom,Polynomial.coeff_map] at hl
  exact hl

end
end PhaseTwo.ManuscriptEmbedding.Model
