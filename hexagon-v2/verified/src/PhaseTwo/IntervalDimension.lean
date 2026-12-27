import PhaseTwo.GroupInterval
import PhaseTwo.OrbitFace

/-!
# Dimensions for restricting the Lie chart

A pointed étale product on the group side already gives the dimension
identity on both sides. This avoids a separate computation of orbit
dimensions from the Weyl label.
-/
namespace PhaseTwo.Interval
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {n y : G.Point K} {x : Null G} {red : G.Reductive}


open _root_.PhaseTwo.Branch

section Affine

variable {R : Type} [CommRing R] [Algebra K R]
    [Algebra.FiniteType K R] [Algebra.FiniteType K B]
    [IsDomain R] [IsDomain B] {a : R →ₐ[K] K} {b : B →ₐ[K] K} {f : R →ₐ[K] B}

omit [CharP K 2] [IsDomain B] in
theorem jet_injective (h : JetAt f b) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra hne
  obtain ⟨v,u,hv,hu⟩ := Chart.meet h (p := AlgHom.id K R) (z := b.comp f)
    Function.surjective_id rfl hne
  apply hu
  change (u.comp (AlgHom.id K R)) r = _
  rw [← hv,AlgHom.comp_apply,hr,map_zero]

theorem jet_dimension (h : JetAt f b) : ringKrullDim R = ringKrullDim B :=
  le_antisymm (dim_mono (jet_injective h)) (approx_of_jet h).upper

theorem model_dimension (h : ModelAt a b) : ringKrullDim R = ringKrullDim B := by
  obtain ⟨t,u,φ,_,_,hφ⟩ := h
  have ht : t ≠ 0 := fun he => ((loc_unit K t).map u).ne_zero
    ((congrArg (u.comp (loc K t)) he).trans (map_zero _))
  let := loc_type K t
  let : IsDomain (Localization.Away t) := by
    apply IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers t)
    rintro _ ⟨k,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k ht)
  exact (jet_dimension hφ).trans (jet_dimension (loc_jet u)).symm

end Affine

variable [Algebra.FiniteType K C] {Q : AffineGroup K C} {redQ : Q.Reductive} {z : Null Q}

theorem pair_dimension (red : G.Reductive) (d : F.Data) (x : Null G) :
    ringKrullDim (Coord x.property) = ringKrullDim (GroupCoord red x) := by
  obtain ⟨_,⟨_,hl,hg⟩,_⟩ := paired_face.{0} red d x
  exact hl.dimension.trans hg.dimension.symm

theorem pair_poly_dimension (red : G.Reductive) (d : F.Data) (x : Null G) (i : ℕ) :
    ringKrullDim (MvPolynomial (Fin i) (Coord x.property)) =
      ringKrullDim (MvPolynomial (Fin i) (GroupCoord red x)) := by
  let := lie_finite red x
  let := group_finite red x
  let := isJacobsonRing_of_finiteType (A := K) (B := Coord x.property)
  let := isJacobsonRing_of_finiteType (A := K) (B := GroupCoord red x)
  let := Algebra.FiniteType.isNoetherianRing K (Coord x.property)
  let := Algebra.FiniteType.isNoetherianRing K (GroupCoord red x)
  obtain ⟨_,⟨_,hl,hg⟩,_⟩ := paired_face.{0} red d x
  rw [Local.mvpoly_dim_fin hl.dimension,Local.mvpoly_dim_fin hg.dimension]

theorem lie_product_dimension (d : F.Data) {V : Q.Flag} (dQ : V.Data)
    {k : GroupCoord red x →ₐ[K] K} {i : ℕ}
    (h : ModelAt k (Multiplicity.origin (groupOne redQ z) i)) :
    ringKrullDim (Coord x.property) = ringKrullDim (MvPolynomial (Fin i) (Coord z.property)) := by
  let := group_domain red x
  let := group_domain redQ z
  let := group_finite red x
  let := group_finite redQ z
  let := poly_type K (Fin i) (GroupCoord redQ z)
  exact (pair_dimension red d x).trans
    ((model_dimension h).trans (pair_poly_dimension redQ dQ z i).symm)

end
end PhaseTwo.Interval
