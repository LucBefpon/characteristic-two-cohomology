import PhaseTwo.ManuscriptIntervalLieDirect

/-! # Corollary 9.4. One statement including the vertex and arbitrary representatives -/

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


theorem paired_all (d : F.Data) (a : Anti F w n hs)
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val)
    (hy : IsConj (expPoint red x).val y) (hy' : OpenAt F y)
    (hv : F.Implements y v.toLinearMap)
    (hn : IsConj (expPoint red x₀).val n) (ho : OpenAt F n)
    (hw : F.Implements n w.toLinearMap) : PairedSquare d w v hs Lx := by
  by_cases hz : (expPoint red x₀).val = 1
  · obtain ⟨_,rfl⟩ := vertex_marks h₀ hl hz
    have he : n = (expPoint red x₀).val := by
      rw [hz] at hn ⊢
      exact isConj_one_left.mp hn.symm
    subst n
    let b := psiPoint red ⟨y,(On.orbit hy).square⟩
    have hb : (expPoint red b).val = y := congrArg Subtype.val (expPoint_psiPoint red _)
    have hc : (groupOne red b).comp (groupRestrict red b) = (expPoint red x₀).val.eval := by
      rw [hz]
      exact AlgHom.ext (groupOne_apply red b)
    have hz' : x₀.val = 0 := congrArg Subtype.val ((expEquiv red).injective
      (show expEquiv red x₀ = expEquiv red ⟨0,G.local_rsq_zero⟩ from
        Subtype.ext (hz.trans (expPoint_zero red).symm)))
    have hl' : (lieOrigin red b).comp (lieRestrict b) = G.model.atVector x₀.val := by
      rw [hz']
      exact AlgHom.ext (lieOrigin_apply red b)
    obtain ⟨C,_,_,_,Q,r,V,dQ,j,u,z,pr,hu,ho',hp,hi,h⟩ := vertex_square d hc hl' a hw
      (v := v) (by rw [hb];exact hv) (by rw [hb];exact hy') hz
    let i : G.Isomorphism G := ⟨Hom.id G,Hom.id G,rfl,rfl⟩
    have h' := iso_square (x := b) (z := x) red red i (by
      change IsConj (expPoint red b).val (expPoint red x).val
      rw [hb]
      exact hy.symm)
    exact ⟨C,_,_,_,Q,r,V,dQ,j,u,z,pr,hu,ho',hp,hi,h'.trans h⟩
  exact paired_squares d a h₀ hl hy hy' hv hn ho hw hz

end
end PhaseTwo.ManuscriptInterval
