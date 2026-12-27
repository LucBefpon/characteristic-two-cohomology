import PhaseTwo.ResidualProductAction

/-!
# Restriction of invariant functions along the residual slice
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

variable {H : Subgroup (N.Point K)}

open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Orbit
open scoped TensorProduct
open Algebra.TensorProduct

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem group_move (red : G.Reductive) (x : Null G) (p : GroupCoord red x →ₐ[K] R)
    (g : G.Point R) :
    ((groupAction red x).point p g).comp (groupProjection red x) =
      (g⁻¹ * (⟨p.comp (groupProjection red x)⟩ : G.Point R) * g).eval := by
  rw [groupProjection,← AlgHom.comp_assoc,(group_model red x).equiv p g,
    G.involution_point]
  rfl

theorem projection_ext {red : G.Reductive} {x : Null G} {u v : GroupCoord red x →ₐ[K] R}
    (h : u.comp (groupProjection red x) = v.comp (groupProjection red x)) : u = v := by
  apply AlgHom.ext
  intro b
  obtain ⟨a,rfl⟩ := groupProjection_surj red x b
  exact DFunLike.congr_fun h a

variable {M : AffineGroup K B} {red : G.Reductive} {redM : M.Reductive}
    {x : Null G} {z : Null M} {i : GroupCoord red x →ₐ[K] GroupCoord redM z}

theorem slice_point {e : M.Hom G} (n : G.Point K)
    (hi : i.comp (groupProjection red x) =
      (e.point (⟨groupProjection redM z⟩ : M.Point (GroupCoord redM z)) *
        base (GroupCoord redM z) n).eval)
    (p : GroupCoord redM z →ₐ[K] R) :
    (⟨(p.comp i).comp (groupProjection red x)⟩ : G.Point R) =
      e.point (⟨p.comp (groupProjection redM z)⟩ : M.Point R) * base R n := by
  apply Point.ext
  change (p.comp i).comp (groupProjection red x) = _
  rw [AlgHom.comp_assoc,hi]
  change (Point.extend p (e.point _ * base _ n)).eval = _
  rw [map_mul,extend_base]
  rfl

theorem slice_first {e : M.Hom G} (n : G.Point K)
    (hc : ∀ {R : Type} [CommRing R] [Algebra K R] (m : M.Point R),
      base R n * e.point m = e.point m * base R n)
    (hi : i.comp (groupProjection red x) =
      (e.point (⟨groupProjection redM z⟩ : M.Point (GroupCoord redM z)) *
        base (GroupCoord redM z) n).eval) (v : groupRing red x) :
    i v.val ∈ groupRing redM z := by
  intro R _ _ p g hg
  have he : ((groupAction redM z).point p g).comp i =
      (groupAction red x).point (p.comp i) (e.point g) := by
    apply projection_ext
    rw [group_move,slice_point n hi]
    have h := slice_point n hi ((groupAction redM z).point p g)
    rw [group_move] at h
    refine (congrArg Point.eval h).trans ?_
    change (e.point (g⁻¹ * (⟨p.comp (groupProjection redM z)⟩ : M.Point R) * g) *
      base R n).eval = _
    rw [map_mul,map_mul,map_inv]
    simp only [mul_assoc,hc]
  exact (DFunLike.congr_fun he v.val).trans (v.property R _ _ (e.inFirst hg))

end
end PhaseTwo.Residual

