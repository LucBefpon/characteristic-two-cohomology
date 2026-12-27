import PhaseTwo.ManuscriptIntervalLieInduction
import CharTwo.TowerCompatibility

/-! # Corollary 9.4. Returning to the specified residual group in the ordinary Lie case -/

namespace PhaseTwo.ManuscriptInterval
open _root_.PhaseTwo.Slice
open _root_.PhaseTwo.Interval CharTwo.Extension.OrbitGeometry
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


variable {v : F.P ≃ₗ[ℤ] F.P} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}
    {k : GroupCoord red x →ₐ[K] K}
variable {x₀ : Null G} {c : GroupCoord red x →ₐ[K] K} {y₀ : G.Point K}
    {v₀ : F.P ≃ₗ[ℤ] F.P} {k₀ : GroupCoord red x₀ →ₐ[K] K}
variable {Lx : Coord x.property →ₐ[K] K} {a : F.P} {p : d.RootGroups}
open CharTwo.Lattice
variable {r : ℕ} {τ : F.P →ₗ[ℤ] CharTwo.Lattice r} {hr : Function.Surjective τ}


theorem iso_square [Algebra.FiniteType K B] {Q : AffineGroup K B} {z : Null Q}
    (red : G.Reductive) (redQ : Q.Reductive) (i : G.Isomorphism Q)
    (hc : IsConj (i.hom.point (expPoint red x).val) (expPoint redQ z).val) :
    Square (quotient z.property) (quotient x.property) (lieOrigin redQ z) (lieOrigin red x) := by
  obtain ⟨e,he,he'⟩ := iso_lie_orbit red redQ i hc
  refine .equiv i.onCone e ?_ he'
  apply AlgHom.ext
  intro t
  obtain ⟨b,rfl⟩ := Q.polyD.restrict_surjective t
  change e (lieRestrict z b) = quotient x.property (i.hom.pullN (Q.polyD.restrict b))
  rw [he,Hom.pullN_restrict]
  rfl

section
variable [Algebra.FiniteType K ((Hull.scheme (transverse (subtorus F.T hs))).rightInvariants
      (inner (subtorus F.T hs)).τ.range)]
    {V : (residual (subtorus F.T hs)).Flag}
    {redQ : (residual (subtorus F.T hs)).Reductive}
    {z : Null (residual (subtorus F.T hs))}
    {j : V.P →ₗ[ℤ] F.P} {u : V.P ≃ₗ[ℤ] V.P}

theorem PairedSquare.direct (h : PairedSquare d w v hs Lx) (a : Anti F w n hs)
    (hz : V.Implements (expPoint redQ z).val u.toLinearMap)
    (hp : ∀ t, j (u t) = v (j t))
    (hj : ∀ t, (residualMap (subtorus F.T hs)).point
      ((Hull.torus _ F.T (torus_subcentral F.T hs)).τ t) = V.T.τ (pullPoints K j t)) :
    LieSquare x z Lx (lieOrigin redQ z) (p_w d w + r_w w) := by
  obtain ⟨C,_,_,_,Q,redf,W,df,jf,uf,zf,pr,hzf,_,hpf,⟨i,hi⟩,hl⟩ := h
  have ha := transport_label a pr hz hzf hp hpf i.hom (fun t => (congrArg i.hom.point
    (hj t).symm).trans (hi t))
  have hc := conjugate_lifts redf df ha hzf
    (by rw [← map_inv,(invol_iff _).mp (expPoint redQ z).property])
    ((invol_iff _).mp (expPoint redf zf).property)
  exact Square.trans hl ((iso_square redQ redf i hc).affine _)

end

theorem LieSquare.restricts [Algebra.FiniteType K B] {Q : AffineGroup K B}
    {z : Null Q} {l : ℕ} {Lz : Coord z.property →ₐ[K] K}
    (red : G.Reductive) (redQ : Q.Reductive) (h : LieSquare x z Lx Lz l) :
    Restricts (quotient x.property) (quotient z.property) Lx Lz l := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K Q.Cone := Algebra.FiniteType.of_surjective _ Q.polyD.restrict_surjective
  let := lie_finite red x
  let := lie_finite redQ z
  exact PolynomialSquare.restricts h (quotient_surjective x.property) (quotient_surjective z.property)

end
end PhaseTwo.ManuscriptInterval
