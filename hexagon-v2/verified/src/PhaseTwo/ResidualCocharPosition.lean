import PhaseTwo.ResidualCocharGroup

/-!
# Scheme compatibility of the actual centralizer torus
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A : Type} [Field K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
 
open Module

variable {B R R' : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [CommRing R'] [Algebra K R'] {N : AffineGroup K B} {U : N.Torus F.rank}
    {S : N.Torus s} {θ : N.Hom N} {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

theorem torus_position [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
    (red : G.Reductive) (d : F.Data) (hn : F.Implements n w.toLinearMap)
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}
    (hθ : (Hull.incl (transverse (subtorus F.T hs))).comp θ =
      (conjugate n).comp (Hull.incl (transverse (subtorus F.T hs)))) :
    TorusPosition F w π
      (Hull.torus (transverse (subtorus F.T hs)) F.T (torus_subcentral F.T hs))
      (inner (subtorus F.T hs)) θ := by
  let J := transverse (subtorus F.T hs)
  let U := Hull.torus J F.T (torus_subcentral F.T hs)
  refine ⟨inherited_maximal red d _,fun t => Hull.point_inj J (subtorus_at F.T hs t),?_⟩
  intro t
  obtain ⟨u,hu,he⟩ := hn t
  have hq : pullPoints K w.toLinearMap t = u := by
    funext i
    exact (he (unitVector i)).trans (character_unit _ _)
  apply Hull.point_inj J
  change ((Hull.incl J).comp θ).point (U.τ t) = F.T.τ (pullPoints K w.toLinearMap t)
  rw [hθ,hq]
  exact (conjugate_at n (F.T.τ t)).trans hu

variable [Infinite K]

def cochart (U : N.Torus r) (f : CharTwo.Lattice s →ₗ[ℤ] CharTwo.Lattice r) : N.SplitMap s where
  hom R _ _ := (U.splitMap.hom R).comp (pushUnits R f)
  natural := fun p x => torusPoint_natural U f p x

def postchart (U : N.Torus r) (θ : N.Hom N) : N.SplitMap r where
  hom R _ _ := θ.point.comp (U.splitMap.hom R)
  natural := by
    intro R R' _ _ _ _ p x
    change Point.extend p (θ.point (U.splitMap.hom R x)) = θ.point _
    rw [hom_extend,U.splitMap.natural]

theorem TorusPosition.place_test (z : TorusPosition F w π U S θ) (y : Fin s → Rˣ) :
    S.splitMap.hom R y = U.splitMap.hom R (pushUnits R (torusDual π) y) := by
  refine SplitMap.hom_ext (f := S.splitMap) (g := cochart U (torusDual π)) ?_ R y
  intro t
  change S.splitMap.hom K t = U.splitMap.hom K (pushUnits K (torusDual π) t)
  rw [S.splitMap_ground,U.splitMap_ground,pushUnits_dual,z.place]

theorem TorusPosition.conjugates_test (z : TorusPosition F w π U S θ) (x : Fin F.rank → Rˣ) :
    θ.point (U.splitMap.hom R x) =
      U.splitMap.hom R (pushUnits R (torusDual w.toLinearMap) x) := by
  refine SplitMap.hom_ext (f := postchart U θ) (g := cochart U (torusDual w.toLinearMap)) ?_ R x
  intro t
  change θ.point (U.splitMap.hom K t) =
    U.splitMap.hom K (pushUnits K (torusDual w.toLinearMap) t)
  rw [U.splitMap_ground,pushUnits_dual,z.conjugates]

theorem TorusPosition.difference (z : TorusPosition F w π U S θ)
    (h : Anti F w n hs) (p : Plus F w n hρ) (c : CocharacterForm F w π ρ)
    (x : Fin r → Rˣ) (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ) :
    (θ.point (U.splitMap.hom R (c.equivUnits R (x,a,b))))⁻¹ *
      U.splitMap.hom R (c.equivUnits R (x,a,b)) =
      S.splitMap.hom R ((c.splitUnits R).symm (a,b^2)) := by
  rw [z.conjugates_test,z.place_test,← map_inv,← map_mul,c.difference_units h p]

end
end PhaseTwo.Residual

