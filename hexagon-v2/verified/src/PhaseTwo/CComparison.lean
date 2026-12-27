import PhaseTwo.SliceAll
import PhaseTwo.SlicePoints
import PhaseTwo.SpanAll
import PhaseTwo.MultiplicityLocalPair

/-!
# Theorem C, tangent cones and local numerical invariants at every mark

We use the same affine dimension and the same residual orbit for both
products. The local comparison reduces to an unconditional comparison
at the two vertices. The vertex case includes the linear span statement.
-/
namespace PhaseTwo.Slice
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

theorem Paired.equal (h : Paired d w v hs c Lx) : EqualAt c Lx := by
  obtain ⟨C,_,_,_,Q,redQ,V,dQ,j,u,z,_,_,_,_,_,hg,hl⟩ := h
  let := group_finite red x
  let := lie_finite red x
  let := group_finite redQ z
  let := lie_finite redQ z
  let := poly_type K (Fin (p_w d w + r_w w)) (GroupCoord redQ z)
  let := poly_type K (Fin (p_w d w + r_w w)) (Coord z.property)
  exact paired_products redQ z (Span.vertex redQ z) hg.localIso hl.localIso

/-- The three local comparisons for any pair of corresponding points. -/
theorem comparison
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val) : EqualAt c Lx := by
  by_cases he : (expPoint red x₀).val = 1
  · obtain ⟨rfl,rfl⟩ := vertex_marks h₀ hl he
    exact paired_vertices red x (Span.vertex red x)
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨n,hn,hi,ho,w,hw,_⟩ := exists_open_normalizer red d _ (expPoint red x₀).property
  obtain ⟨y,hy,_,hy',v,hv,_⟩ := exists_open_normalizer red d _ (expPoint red x).property
  obtain ⟨s,π,hs,h⟩ := anti_exists hw hi
  exact (paired_models d h h₀ hl hy hy' hv hn ho hw he).equal

theorem all_group_points (red : G.Reductive) (x : Null G) (c : GroupCoord red x →ₐ[K] K) :
    ∃ (x₀ : Null G) (Lx : Coord x.property →ₐ[K] K),
      c.comp (groupRestrict red x) = (expPoint red x₀).val.eval ∧
      Lx.comp (lieRestrict x) = G.model.atVector x₀.val ∧ EqualAt c Lx := by
  obtain ⟨x₀,hc,Lx,hl⟩ := group_point c
  exact ⟨x₀,Lx,hc,hl,comparison hc hl⟩

theorem all_lie_points (red : G.Reductive) (x : Null G) (Lx : Coord x.property →ₐ[K] K) :
    ∃ (x₀ : Null G) (c : GroupCoord red x →ₐ[K] K),
      c.comp (groupRestrict red x) = (expPoint red x₀).val.eval ∧
      Lx.comp (lieRestrict x) = G.model.atVector x₀.val ∧ EqualAt c Lx := by
  obtain ⟨x₀,hl,c,hc⟩ := lie_point red Lx
  exact ⟨x₀,c,hc,hl,comparison hc hl⟩


end
end PhaseTwo.Slice
