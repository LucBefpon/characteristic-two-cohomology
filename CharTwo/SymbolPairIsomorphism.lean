import CharTwo.ChangeCoordinates
import CharTwo.SymbolPGLTransport
import CharTwo.VertexClosedImmersion

/-!
# Moving positive pairs along scheme isomorphisms

Preserve the actual torus chart during transport. This ensures that the
integral lattices on the two sides of the transport are definitionally
equal, even for groups of different isogeny types in the ambient theory.
-/
namespace CharTwo.AffineGroup.Isomorphism
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)

def reverse : H.Isomorphism G := ⟨i.inv,i.hom,i.right,i.left⟩

def thenIso {C : Type} [CommRing C] [Algebra K C] {L : AffineGroup K C} (j : H.Isomorphism L) :
    G.Isomorphism L where
  hom := j.hom.comp i.hom
  inv := i.inv.comp j.inv
  left := by
    change i.inv.comp ((j.inv.comp j.hom).comp i.hom) = _
    rw [j.left]
    exact i.left
  right := by
    change j.hom.comp ((i.hom.comp i.inv).comp j.inv) = _
    rw [i.right]
    exact j.right

def inner (g : G.Point K) : G.Isomorphism G where
  hom := conjugate g
  inv := conjugate g⁻¹
  left := Hom.ext (by
    change (conjugate g).pull.comp (conjugate g⁻¹).pull = AlgHom.id K A
    rw [← conjugate_mul,mul_inv_cancel,conjugate_one])
  right := Hom.ext (by
    change (conjugate g⁻¹).pull.comp (conjugate g).pull = AlgHom.id K A
    rw [← conjugate_mul,inv_mul_cancel,conjugate_one])

theorem inv_point {R : Type} [CommRing R] [Algebra K R] (x : G.Point R) :
    i.inv.point (i.hom.point x) = x := by
  change (i.inv.comp i.hom).point x = _
  rw [i.left]
  rfl

theorem hom_point {R : Type} [CommRing R] [Algebra K R] (x : H.Point R) :
    i.hom.point (i.inv.point x) = x := by
  change (i.hom.comp i.inv).point x = _
  rw [i.right]
  rfl

def points (R : Type) [CommRing R] [Algebra K R] : G.Point R ≃* H.Point R where
  toFun := i.hom.point
  invFun := i.inv.point
  left_inv := i.inv_point
  right_inv := i.hom_point
  map_mul' := map_mul i.hom.point

/-- Reuse transport of Borels by a Zariski homeomorphism of groups of points. -/
def homeo : PGL2.PointIso G H :=
  ⟨i.points K,fun h => i.hom.preimage_closed h,fun h => i.inv.preimage_closed h⟩

theorem mem_sub (M : Subgroup (G.Point K)) (x : G.Point K) :
    i.hom.point x ∈ i.homeo.sub M ↔ x ∈ M := by
  change i.homeo.e x ∈ (i.homeo.sub M : Set _) ↔ _
  rw [i.homeo.pre,Set.mem_preimage,MulEquiv.symm_apply_apply]
  rfl

def moveTorus {r : ℕ} (T : G.Torus r) : H.Torus r where
  τ := i.hom.point.comp T.τ
  closed := by
    rw [MonoidHom.range_comp]
    exact i.homeo.closed T.closed
  regular a := T.regular (i.hom.pull a)
  coordinates j := by
    obtain ⟨a,ha⟩ := T.coordinates j
    refine ⟨i.inv.pull a,fun t => ?_⟩
    rw [MonoidHom.comp_apply,← Hom.point_eval,i.inv_point,ha]

theorem torus_range {r : ℕ} (T : G.Torus r) :
    (i.moveTorus T).τ.range = i.homeo.sub T.τ.range :=
  MonoidHom.range_comp _ _

theorem move_maximal {r : ℕ} {T : G.Torus r} (h : T.Maximal) : (i.moveTorus T).Maximal := by
  intro l S hs
  rw [torus_range] at hs ⊢
  have hr : (i.reverse.moveTorus S).τ.range = i.homeo.sub.symm S.τ.range :=
    i.reverse.torus_range S
  have e := h (i.reverse.moveTorus S) (by rw [hr];exact i.homeo.sub.le_symm_apply.mpr hs)
  rw [← e,hr,OrderIso.apply_symm_apply]

abbrev moveFlag (F : G.Flag) : H.Flag where
  rank := F.rank
  T := i.moveTorus F.T
  maximal := i.move_maximal F.maximal
  plus := i.homeo.sub F.plus
  minus := i.homeo.sub F.minus
  positive := i.homeo.borel F.positive
  negative := i.homeo.borel F.negative
  opposite := by rw [← map_inf,F.opposite,i.torus_range]

theorem move_τ (F : G.Flag) (t : TorusPoints K F.rank) :
    (i.moveFlag F).T.τ t = i.hom.point (F.T.τ t) := rfl

theorem move_plus (F : G.Flag) (x : G.Point K) :
    i.hom.point x ∈ (i.moveFlag F).plus ↔ x ∈ F.plus := i.mem_sub _ _

theorem move_minus (F : G.Flag) (x : G.Point K) :
    i.hom.point x ∈ (i.moveFlag F).minus ↔ x ∈ F.minus := i.mem_sub _ _

theorem move_range (F : G.Flag) (x : G.Point K) :
    i.hom.point x ∈ (i.moveFlag F).T.τ.range ↔ x ∈ F.T.τ.range := by
  rw [← (i.moveFlag F).opposite,← F.opposite,Subgroup.mem_inf,Subgroup.mem_inf,
    i.move_plus,i.move_minus]

end
end CharTwo.AffineGroup.Isomorphism
