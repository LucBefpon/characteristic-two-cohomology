import PhaseTwo.SliceRoot

/-! # Strict reduction of a marked pair by semisimple rank -/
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

theorem first_exists (red : G.Reductive) (d : F.Data)
    (hy : IsConj (expPoint red x₀).val y₀) (ho : OpenAt F y₀)
    (hv : F.Implements y₀ v₀.toLinearMap) (hne : (expPoint red x₀).val ≠ 1) :
    ∃ a : F.P, First d v₀ a ∧ d.DominantRoot a := by
  have hi := (On.orbit hy).square
  obtain ⟨s,τ,hτ,p₀⟩ := plus_exists hv hi
  obtain ⟨D,dL,e,r,b,hc,_⟩ := moving_cascade red d hy hv p₀
  obtain ⟨a,l⟩ := moving_nonempty (central_reductive red d hτ) b r
    (fun h => by
      obtain ⟨q,hq⟩ := isConj_iff.mp hc.symm
      rw [h,mul_one,mul_inv_cancel] at hq
      exact hne hq.symm)
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  obtain ⟨hw,hΩ,hsg⟩ := open_label red d hi hv (open_cell_self ho)
  exact ⟨a,l,rank.support,hd,l.root,l.dominant rank.support hw hΩ hsg⟩

theorem one_step (d : F.Data)
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val)
    (hy : IsConj (expPoint red x).val y) (hy' : OpenAt F y)
    (hv : F.Implements y v.toLinearMap)
    (hy₀ : IsConj (expPoint red x₀).val y₀) (hy₀' : OpenAt F y₀)
    (hv₀ : F.Implements y₀ v₀.toLinearMap) (hne : (expPoint red x₀).val ≠ 1) :
    ∃ (n : G.Point K) (w : F.P ≃ₗ[ℤ] F.P)
      (s : ℕ) (π : F.P →ₗ[ℤ] CharTwo.Lattice s) (hs : Function.Surjective π),
      Anti F w n hs ∧ F.Implements n w.toLinearMap ∧ n^2 = 1 ∧ n ≠ 1 ∧
    let T := subtorus F.T hs
    let J := transverse T
    ∃ (θ : (Hull.scheme J).Hom (Hull.scheme J))
      (f : Factors (fixed θ) (inner T) θ),
      (Hull.incl J).comp θ = (conjugate n).comp (Hull.incl J) ∧
    let Q := quotientGroup (Hull.separating J) f.central
    let redN := central_reductive red d hs
    letI := f.target_finite redN
    let redQ := f.target redN
    ∃ (V : Q.Flag) (dQ : V.Data) (j : V.P →ₗ[ℤ] F.P)
      (u u₀ : V.P ≃ₗ[ℤ] V.P) (z z₀ : Null Q),
      Projected d w dQ j ∧ ssRank dQ < ssRank d ∧
      (∀ t, w t = -t → v₀ t = -t) ∧
      V.Implements (expPoint redQ z).val u.toLinearMap ∧ OpenAt V (expPoint redQ z).val ∧
      V.Implements (expPoint redQ z₀).val u₀.toLinearMap ∧ OpenAt V (expPoint redQ z₀).val ∧
      (∀ t, j (u t) = v (j t)) ∧ (∀ t, j (u₀ t) = v₀ (j t)) ∧
      (∀ t, (projection (Hull.separating J) f.central).point
        ((Hull.torus J F.T (torus_subcentral F.T hs)).τ t) =
          V.T.τ (CharTwo.Lattice.pullPoints K j t)) ∧
      V.T.τ.range = (Hull.torus J F.T (torus_subcentral F.T hs)).τ.range.map
        (projection (Hull.separating J) f.central).point ∧
      ∃ (b : GroupCoord redQ z →ₐ[K] K) (Lz : Coord z.property →ₐ[K] K),
        b.comp (groupRestrict redQ z) = (expPoint redQ z₀).val.eval ∧
        Lz.comp (lieRestrict z) = Q.model.atVector z₀.val ∧
        ModelAt c (origin b (p_w d w + r_w w)) ∧ ModelAt Lx (origin Lz (p_w d w + r_w w)) := by
  obtain ⟨a,l,g⟩ := first_exists red d hy₀ hy₀' hv₀ hne
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let := red.domain
  let p := rank.rootGroups hd
  let r := p.root a l.root
  let w := reflEquiv d a l.root
  have hn : F.Implements r.n w.toLinearMap := r.implements
  have hi := (invol_iff _).mpr r.inv
  have hn' := r.n_ne l.root
  have hx₀ := first_on red d hy₀ hv₀ l r
  obtain ⟨k,hk⟩ := on_trans ⟨c,h₀⟩ hx₀
  obtain ⟨k₀,hk₀⟩ := hx₀
  obtain ⟨s,π,hs,h⟩ := root_anti r l.root
  obtain ⟨redN,_,_,θ,hθ,f⟩ := h.realize red d hn hi
  let := f.target_finite redN
  obtain ⟨D,dM,ρ,hρ,p₀,base,dQ,j,pr,hj,hV,_,m,u,u',z,lab,hz,_,
      m₀,u₀,u₀',z₀,lab₀,hz₀,b,hb,hb',Lz,hl',hl''⟩ :=
    root_pair g l (rank.spaces hd) rank.central rfl hl h hn hi hy hy' hv hk h₀
      hy₀ hy₀' hv₀ hk₀ hθ f
  refine ⟨r.n,w,s,π,hs,h,hn,hi,hn',θ,f,hθ,_,dQ,j,u',u₀',z,z₀,pr,
    lab.smaller hn',lab₀.nested,?_,?_,?_,?_,lab.projection,lab₀.projection,hj,hV,
    b,Lz,hb,hl',hb',hl''⟩
  · rw [hz]; exact lab.quotient
  · rw [hz]; exact lab.dense
  · rw [hz₀]; exact lab₀.quotient
  · rw [hz₀]; exact lab₀.dense


end
end PhaseTwo.Slice
