import PhaseTwo.CGraded

/-! # The Lie tangent algebra is a domain at all paired geometric points -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open _root_.PhaseTwo.Slice
open _root_.PhaseTwo.Interval CharTwo.Extension.OrbitGeometry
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
open CharTwo.Extension.TangentAndRees



open Cone
open CharTwo.ExtensionA204.FaceAndDoubleRees

theorem domain_vertex (r : G.Reductive) (z : Null G) :
    IsDomain (Tangent (RingHom.ker (lieOrigin r z))) := by
  let := coord_domain r z
  rw [lie_ideal_eq]
  exact (lieTangentEquiv r z).injective.isDomain (lieTangentEquiv r z)

omit [CharP K 2] [IsAlgClosed K] in
theorem domain_product {p : B →ₐ[K] K} (hp : IsDomain (Tangent (RingHom.ker p))) (i : ℕ) :
    IsDomain (Tangent (RingHom.ker (origin p i))) := by
  induction i with
  | zero =>
    obtain ⟨e,_⟩ := equivalent_equiv _ (origin_zero p)
    exact e.injective.isDomain e
  | succ i ih =>
    obtain ⟨e,_⟩ := equivalent_equiv _ (origin_succ p i)
    let a := e.trans (line_graded _)
    exact a.injective.isDomain a

theorem domain_from_models (h : Slice.Paired d w v hs c Lx) :
    IsDomain (Tangent (RingHom.ker Lx)) := by
  obtain ⟨C,_,_,_,Q,redQ,V,dQ,j,u,z,_,_,_,_,_,_,hl⟩ := h
  let := lie_finite red x
  let := lie_finite redQ z
  let := poly_type K (Fin (p_w d w + r_w w)) (Coord z.property)
  have := domain_product (domain_vertex redQ z) (p_w d w + r_w w)
  obtain ⟨e,_⟩ := equivalent_local hl.localIso
  exact e.injective.isDomain e

theorem domain_at
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val) :
    IsDomain (Tangent (RingHom.ker Lx)) := by
  by_cases he : (expPoint red x₀).val = 1
  · obtain ⟨rfl,rfl⟩ := vertex_marks h₀ hl he
    exact domain_vertex red x
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨n,hn,hi,ho,w,hw,_⟩ := exists_open_normalizer red d _ (expPoint red x₀).property
  obtain ⟨y,hy,_,hy',v,hv,_⟩ := exists_open_normalizer red d _ (expPoint red x).property
  obtain ⟨s,π,hs,h⟩ := anti_exists hw hi
  exact domain_from_models (paired_models d h h₀ hl hy hy' hv hn ho hw he)

end
end PhaseTwo.OrbitFieldGradedLocal
