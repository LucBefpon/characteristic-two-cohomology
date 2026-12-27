import PhaseTwo.ManuscriptLateBlocksSeparate

/-! # Theorem 12.6, the ambient root groups on a Levi face

An embedding matching the two torus charts takes a nonconstant simple
parameter to one with nonzero tangent. The rank-one space and uniqueness
of a scaled path identify its image, including the negative sign.
-/
namespace PhaseTwo.ManuscriptLate.Blocks
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.PhaseTwo.AC CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.DerivedCover PhaseTwo.Derived PhaseTwo.Rep
open CharTwo.Vertex CharTwo.AstraSprint.Levi
set_option autoImplicit false
set_option maxHeartbeats 990000
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {L : AffineGroup K B} {M : AffineGroup K C}
    {ι : L.Hom G} {κ : M.Hom G} {F : G.Flag} {J : L.Flag} {d : F.Data} {e : J.Data}
    {i j : Node d}
open Polynomial
variable {u : J.P ≃ₗ[ℤ] F.P} {a : F.P} {b : J.P}

def move (h : Matches ι u) (p : J.Parameter b) (he : u b = a) : F.Parameter a where
  u t := ι.point (p.u t)
  zero := by rw [p.zero,map_one]
  add x y := by rw [p.add,map_mul]
  regular z := p.regular (ι.pull z)
  scales t x := by
    obtain ⟨s,rfl⟩ := Matches.onto u t
    rw [← h,← map_inv,← map_mul,← map_mul,p.scales,← he,character_pull,
      LinearEquiv.coe_coe,u.symm_apply_apply]

variable [IsAlgClosed K] [CharP K 2]

theorem move_ne (h : Matches ι u) (hi : ι.ClosedImmersion) (p : J.Parameter b)
    (hp : p.vector ≠ 0) (he : u b = a) : (move h p he).vector ≠ 0 := by
  have hh : (move h p he).path = ι.point p.path := by
    apply Point.polynomial_ext
    intro t
    rw [Parameter.path_at]
    change ι.point (p.u t) = _
    rw [← p.path_at]
    rfl
  intro hz
  apply hp
  apply Subtype.ext
  apply Dual.ext
  intro f
  obtain ⟨g,rfl⟩ := hi f
  have ht := congrArg (fun v : G.lie => v.val.lin g) hz
  change (move h p he).vector.val.lin g = 0 at ht
  rw [Parameter.vector_apply,hh,Hom.point_eval,← p.vector_apply] at ht
  exact ht

variable [Algebra.FiniteType K A]

theorem parameter_image (red : G.Reductive) (ha : a ∈ d.signedRoots)
    (p q : F.Parameter a) (hq : q.vector ≠ 0) (t : K) : ∃ s, q.u s = p.u t := by
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  have hn : a ≠ 0 := d.signedRoot_ne ⟨a,ha⟩
  obtain ⟨c,hc⟩ := rank.spans hn q.vector_weight hq p.vector_weight
  have he : p.path = Path.scale q.path c := by
    apply p.scaled.unique (q.scaled.scale c) rank.support hd ha
    intro f
    rw [Path.scale_eval,Arc.coeff_one_comp_mul,← p.vector_apply,← q.vector_apply,hc]
    rfl
  refine ⟨c*t,?_⟩
  rw [← q.path_at,← p.path_at,he,Path.scale_at]

theorem lift_parameter (red : G.Reductive) (ha : a ∈ d.signedRoots)
    (h : Matches ι u) (hi : ι.ClosedImmersion) (p : F.Parameter a)
    (q : J.Parameter b) (hq : q.vector ≠ 0) (he : u b = a) (t : K) :
    ∃ s, ι.point (q.u s) = p.u t :=
  parameter_image red ha p (move h q he) (move_ne h hi _ hq _) t

end
end PhaseTwo.ManuscriptLate.Blocks
