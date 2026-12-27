import PhaseTwo.EtaleNeighborhoodProductsDef

/-! # The simultaneous products of Theorem C by Jacobian presentations on principal opens -/

namespace PhaseTwo.EtaleNeighborhood
open PhaseTwo.Spectrum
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
open CharTwo.Extension.TangentAndRees
variable {q : B →ₐ[K] K}


theorem invariant_charts {T : AffineGroup K B} [Algebra.FiniteType K B]
    {redT : T.Reductive} {z : Null T} {D : T.Flag} (d : F.Data) (dT : D.Data)
    {r : ℕ}
    (h₁ : ModelAt (groupMark k) (origin (groupMark (groupOne redT z)) r))
    (h₂ : ModelAt (groupMark c) (origin (groupMark (groupOne redT z)) r))
    (h₃ : ModelAt (lieMark red (x := x) Lx) (origin (lieMark redT (x := z) (lieOrigin redT z)) r)) :
    InvariantCharts redT z k c Lx r := by
  obtain ⟨_,⟨_,l,g⟩,_⟩ := paired_face.{0} red d x
  obtain ⟨_,⟨_,l',g'⟩,_⟩ := paired_face.{0} redT dT z
  let := g.ring.finite
  let := l.ring.finite
  let := g'.ring.finite
  let := l'.ring.finite
  exact ⟨scheme_origin h₁,scheme_origin h₂,scheme_origin h₃⟩

theorem scheme_products (d : F.Data)
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val)
    (hne : (expPoint red x₀).val ≠ 1) : SchemeProducts d x₀ c Lx := by
  obtain ⟨n,y,w,v,hn,ho,hw,hy,hy',hv,s,π,hs,h,k,hk,θ,f,hθ,
      D,dM,ρ,hρ,p,b,dQ,j,pr,hj,hj',hρj,m,u,u',z,lab,hz,hprod,hr,hg,hl'⟩ :=
    Slice.all_models d h₀ hl hne
  let redN := central_reductive red d hs
  let redM := f.source redN
  let := f.target_finite redN
  have hi := (On.orbit hn).square
  have hsg := (open_label red d hi hw (open_cell_self ho)).2.2
  obtain ⟨zM,hzM⟩ := (expEquiv redM).surjective ⟨m,(invol_iff _).mpr lab.label.inv⟩
  have hm : (expPoint redM zM).val = m := congrArg Subtype.val hzM
  have h₁ := invariant_product d h hw hi hsg hy hy' hv hk hθ f p b lab hz hm
  have h₂ := transport h₀ hk hn h₁
  let redQ := f.target redN
  let := group_finite red x
  let := lie_finite red x
  let := group_finite redQ z
  let := lie_finite redQ z
  exact ⟨n,y,w,v,hn,ho,hw,hy,hy',hv,s,π,hs,h,k,hk,θ,f,hθ,
    D,dM,ρ,hρ,p,b,dQ,j,pr,hj,hj',hρj,m,u,u',z,lab,hz,scheme_origin hprod,hr,
    scheme_origin hg,scheme_origin hl',f.central_isogeny redN,lab.rank.trans_lt hr,zM,hm,
    invariant_charts d dM h₁ h₂ (lie_product h₀ hl h₂)⟩


end
end PhaseTwo.EtaleNeighborhood
