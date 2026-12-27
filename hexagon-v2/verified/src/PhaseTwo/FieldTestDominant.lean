import PhaseTwo.FieldTestAway

/-! # Extending a dominant equivariant rational map with all test identities -/
namespace PhaseTwo.FieldTest
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
open CharTwo.ExtensionA204.IntegrationDischarge
open Algebra.TensorProduct
variable {K L B C : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
    {R : Type} [CommRing R] [Algebra L R]
variable {D E : Type} [CommRing D] [Algebra K D] [CommRing E] [Algebra L E]
    {k : D →+* E} (w : Scalar.Extends K L k)

theorem point_away [Algebra K R] [IsScalarTower K L R] {s : B}
    (p : C →ₐ[L] R) (hp : IsUnit (p (j s))) :
    (away_extends h s).point (awayLiftAlgHom p hp) =
      awayLiftAlgHom (h.point p) (s := s) hp := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  ext b
  change awayLiftAlgHom p hp (away j s (algebraMap B _ b)) =
    awayLiftAlgHom (h.point p) (s := s) hp (algebraMap B _ b)
  rw [away_apply,awayLiftAlgHom_algebraMap]
  exact (awayLiftAlgHom_algebraMap (h.point p) (s := s) hp b).symm

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction D}
    {X' : (G.extendField L).AlgebraAction C} {Y' : (G.extendField L).AlgebraAction E}

def Compatible (X : G.AlgebraAction B) (X' : (G.extendField L).AlgebraAction C) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
    (p : C →ₐ[L] R) (g : (G.extendField L).Point R),
    h.point (X'.point p g) = X.point (h.point p) (G.restrictPoint L R g)

theorem dominant (hx : Compatible h X X') (hy : Compatible w Y Y')
    (hd : DominantEquivariantRationalMap X Y) : DominantEquivariantRationalMap X' Y' := by
  obtain ⟨s,hs,f,hi,hf⟩ := hd
  have hs' : k s ≠ 0 := fun e => hs (w.injective (e.trans (map_zero k).symm))
  refine ⟨k s, hs',map h (away_extends w s) f,map_injective h _ hi,?_⟩
  intro R _ _ p hp g hgp
  let := Algebra.compHom R (algebraMap K L)
  let := IsScalarTower.of_compHom K L R
  apply point_injective h
  rw [point_map h (away_extends w s),point_away w,hx,
    point_map h (away_extends w s),point_away w]
  have e (q : D →ₐ[K] R) (hq : IsUnit (q s)) (he : q = Y.point (w.point p) (G.restrictPoint L R g)) :
      (awayLiftAlgHom q hq).comp f = X.point
        ((awayLiftAlgHom (w.point p) (s := s) hp).comp f) (G.restrictPoint L R g) := by
    subst q
    exact hf R (w.point p) hp (G.restrictPoint L R g) hq
  exact e _ hgp (hy R p g)

end
end PhaseTwo.FieldTest
