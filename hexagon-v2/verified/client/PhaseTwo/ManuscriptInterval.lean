import PhaseTwo.ManuscriptIntervalModels

/-! # Corollary 9.4. Restriction of the four ambient local models to labelled closures -/

namespace PhaseTwo.ManuscriptInterval
open _root_.PhaseTwo.Slice _root_.PhaseTwo.Spectrum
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


open CharTwo.Vertex CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open _root_.PhaseTwo.CReview _root_.PhaseTwo.ManuscriptOrbit.Models
open scoped Classical
universe u
variable {I J : Finset F.P}

/-- The open normalizer and the paired Lie representative may be prescribed.
Both labels are those of the actual paired orbit closures. -/
theorem corollary_9_4 (i : PairedIndex.{u} red d x I) (t : PairedIndex.{u} red d x₀ J)
    (hIJ : I ⊆ J) (hn : IsConj (expPoint red x₀).val n) (ho : OpenAt F n)
    (hw : F.Implements n w.toLinearMap) : Models i t n w := by
  have hc := interval_order i.stable t.stable i.lie t.lie
  have h₀ := (on_group_ideal red x x₀).mpr (hc.2.mpr hIJ)
  obtain ⟨Lx,hLx⟩ := (mem_closure _ _).mp ((paired_incidence red x x₀).mp h₀)
  obtain ⟨k,hk⟩ := on_trans h₀ (On.orbit hn)
  obtain ⟨c,hc⟩ := h₀
  have hi := (On.orbit hn).square
  obtain ⟨y,hy,_,ho',v,hv,_⟩ := exists_open_normalizer red d _ (expPoint red x).property
  obtain ⟨s,π,hs,h⟩ := anti_exists hw ((invol_iff _).mp hi)
  obtain ⟨_,_,_,θ,hθ,f⟩ := h.realize red d hw hi
  let hR := (reductive_root_hypotheses d red).1
  refine ⟨open_action hR t.stable t.lie hn ho hw,hi,k,Lx,marked hk hLx hi,
    y,v,hy,ho',hv,open_action hR i.stable i.lie hy ho' hv,s,π,hs,h,θ,f,hθ,?_⟩
  let redN := central_reductive red d hs
  let := f.target_finite redN
  obtain ⟨D,dM,ρ,hρ,p,b,dQ,j,pr,hj,hj',hρj,m,u,u',z,zM,lab,hz,hm,hfour⟩ :=
    four d h hc hLx hy ho' hv hn ho hw hk hθ f
  obtain ⟨hQ,hM⟩ := simple_images t.stable t.lie hn ho hw b p pr
  obtain ⟨_,hu,huM,huQ⟩ := interval_actions hR i.stable t.stable i.lie t.lie
    hn ho hw hy ho' hv p pr lab
  exact ⟨D,dM,ρ,hρ,p,b,dQ,j,pr,hj,hj',hρj,m,u,u',z,zM,lab,hz,hm,hQ,hM,hu,huM,huQ,hfour,
    hfour.charts (marked hk hLx hi)⟩

end
end PhaseTwo.ManuscriptInterval
