import PhaseTwo.ResidualProductSlice

/-!
# Invariant functions on an algebraic family of translated slices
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

variable {D : Type} [CommRing D] [Algebra K D]
    [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {M : AffineGroup K B} {red : G.Reductive} {redM : M.Reductive}
    {x : Null G} {z : Null M} {i : GroupCoord red x →ₐ[K] GroupCoord redM z}

theorem groupRing_squares (red : G.Reductive) (x : Null G) :
    Local.Squares (groupRing red x).val.toRingHom :=
  fun y => ⟨⟨y^2,(groupAction red x).squares_le (sq_mem K y)⟩,rfl⟩

theorem translated_slice {e : M.Hom G} (n : G.Point K)
    (hc : ∀ {R : Type} [CommRing R] [Algebra K R] (m : M.Point R),
      base R n * e.point m = e.point m * base R n)
    (hi : i.comp (groupProjection red x) =
      (e.point (⟨groupProjection redM z⟩ : M.Point (GroupCoord redM z)) *
        base (GroupCoord redM z) n).eval)
    (b : GroupCoord redM z →ₐ[K] R) (j : D →ₐ[K] R)
    (hs : Local.Squares j.toRingHom) (hb : ∀ u : groupRing redM z, b u.val ∈ j.range)
    (k : GroupCoord red x →ₐ[K] R)
    (hg : ∃ g : G.Point R, k.comp (groupProjection red x) =
      (g * (e.point (⟨b.comp (groupProjection redM z)⟩ : M.Point R) * base R n) * g⁻¹).eval)
    (v : groupRing red x) : k v.val ∈ j.range := by
  obtain ⟨g,hg⟩ := hg
  have he : k = (groupAction red x).point (b.comp i) g⁻¹ := by
    apply projection_ext
    rw [group_move,hg,inv_inv,slice_point n hi]
  rw [he]
  apply first_range _ red.smooth _ hs _ _ _ v
  exact fun u => hb ⟨_,slice_first n hc hi u⟩

end
end PhaseTwo.Residual

