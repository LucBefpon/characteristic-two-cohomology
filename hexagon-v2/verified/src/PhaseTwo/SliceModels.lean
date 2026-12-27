import PhaseTwo.SliceDimension
import PhaseTwo.SliceStep
import PhaseTwo.RepTowerIteration
import PhaseTwo.RepTowerIdentity
import PhaseTwo.ChartProduct

/-!
# The paired local product, including its quotient group

The target flag may be chosen during the induction. Its torus and
root data are tracked all the way to the quotient for the original
marked point.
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

def Paired (d : F.Data) (w v : F.P ≃ₗ[ℤ] F.P)
    (hs : Function.Surjective π) (c : GroupCoord red x →ₐ[K] K)
    (Lx : Coord x.property →ₐ[K] K) : Prop :=
  let T := subtorus F.T hs
  let U := Hull.torus (transverse T) F.T (torus_subcentral F.T hs)
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra K C) (_ : Algebra.FiniteType K C)
      (Q : AffineGroup K C) (redQ : Q.Reductive) (V : Q.Flag) (dQ : V.Data)
      (j : V.P →ₗ[ℤ] F.P) (u : V.P ≃ₗ[ℤ] V.P) (z : Null Q),
      Projected d w dQ j ∧ V.Implements (expPoint redQ z).val u.toLinearMap ∧
      OpenAt V (expPoint redQ z).val ∧ (∀ t, j (u t) = v (j t)) ∧
      (∃ i : (residual T).Isomorphism Q, ∀ t,
        i.hom.point ((residualMap T).point (U.τ t)) = V.T.τ (pullPoints K j t)) ∧
      ModelAt c (origin (groupOne redQ z) (p_w d w + r_w w)) ∧
      ModelAt Lx (origin (lieOrigin redQ z) (p_w d w + r_w w))

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
def iso_comp {Q : AffineGroup K B} {R : AffineGroup K C}
    (i : G.Isomorphism Q) (f : Q.Isomorphism R) : G.Isomorphism R where
  hom := f.hom.comp i.hom
  inv := i.inv.comp f.inv
  left := by
    change i.inv.comp ((f.inv.comp f.hom).comp i.hom) = _
    rw [f.left]
    exact i.left
  right := by
    change f.hom.comp ((i.hom.comp i.inv).comp f.inv) = _
    rw [i.right]
    exact f.right

theorem vertex_marks
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val)
    (he : (expPoint red x₀).val = 1) :
    c = groupOne red x ∧ Lx = lieOrigin red x := by
  have hz : x₀.val = 0 := congrArg Subtype.val ((expEquiv red).injective
    (show expEquiv red x₀ = expEquiv red ⟨0,G.local_rsq_zero⟩ from
      Subtype.ext (he.trans (expPoint_zero red).symm)))
  rw [he] at h₀
  rw [hz] at hl
  refine ⟨on_unique (n := 1) h₀ (AlgHom.ext fun a => groupOne_apply red x a),?_⟩
  apply AlgHom.ext
  intro a
  obtain ⟨p,rfl⟩ := lie_surj x a
  exact (DFunLike.congr_fun hl p).trans (lieOrigin_apply red x p).symm

theorem vertex_models (d : F.Data)
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val)
    (h : Anti F w (expPoint red x₀).val hs)
    (hn : F.Implements (expPoint red x₀).val w.toLinearMap)
    (hv : F.Implements (expPoint red x).val v.toLinearMap)
    (ho : OpenAt F (expPoint red x).val)
    (he : (expPoint red x₀).val = 1) : Paired d w v hs c Lx := by
  obtain ⟨rfl,rfl⟩ := vertex_marks h₀ hl he
  have hw := weyl_of_normalizer red d hn ((invol_iff _).mp (expPoint red x₀).property)
  rw [he] at hn
  have he' : ∀ t, w t = t := fun t => DFunLike.congr_fun (hn.unique Implements.one) t
  let j : F.P →ₗ[ℤ] F.P := LinearMap.id
  have pr : Projected d w d j := by
    refine ⟨Function.injective_id,fun t => ⟨fun _ => he' _,fun _ => ⟨t,rfl⟩⟩,
      fun _ => Iff.rfl,fun _ _ _ => rfl⟩
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have hcount := size_formula pr h hw rank.support.signed
  have hz : p_w d w + r_w w = 0 := by omega
  obtain ⟨i,hi⟩ := residual_identity red h he'
  refine ⟨A,_,_,_,G,red,F,d,j,v,x,pr,hv,ho,fun _ => rfl,⟨i,?_⟩,?_,?_⟩
  · intro t
    have ht : pullPoints K j t = t := by
      apply character_separates_points
      intro b
      rw [character_pull]
      rfl
    rw [ht]
    exact congrArg (fun f => Hom.point f
      ((Hull.torus _ F.T (torus_subcentral F.T hs)).τ t)) hi
  · rw [hz];exact ModelAt.zero _
  rw [hz];exact ModelAt.zero _


end
end PhaseTwo.Slice
