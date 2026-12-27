import PhaseTwo.ABComplementCocharacter

/-! # Base change of a cocharacter through the multiplicative parameter -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {w w' a b : G.Point R}
open PhaseTwo.Rep
variable {ρ : (splitTorus K 1).Hom G}
variable {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B} {ι : L.Hom G}
variable (E : Type) [Field E] [Algebra K E]


def scalarAt (ρ : (splitTorus K 1).Hom G) (U : Type) [CommRing U] [Algebra E U] :
    Uˣ →* (G.extendField E).Point U := by
  let : Algebra K U := Algebra.compHom U (algebraMap K E)
  let : IsScalarTower K E U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (G.restrictPoint E U).symm.toMonoidHom.comp (scale ρ U)

theorem scalarAt_spec (ρ : (splitTorus K 1).Hom G) (U : Type) [CommRing U]
    [h : Algebra K U] [Algebra E U] [IsScalarTower K E U] (z : Uˣ) :
    G.restrictPoint E U (scalarAt E ρ U z) = scale ρ U z := by
  have he : h = Algebra.compHom U (algebraMap K E) :=
    Algebra.algebra_ext _ _ fun c => IsScalarTower.algebraMap_apply K E U c
  subst h
  let : Algebra K U := Algebra.compHom U (algebraMap K E)
  let : IsScalarTower K E U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (G.restrictPoint E U).apply_symm_apply _

def scalarLine (ρ : (splitTorus K 1).Hom G) : (G.extendField E).SplitMap 1 where
  hom S _ _ := (scalarAt E ρ S).comp (Pi.evalMonoidHom _ 0)
  natural := by
    intro R S _ _ _ _ f p
    let : Algebra K R := Algebra.compHom R (algebraMap K E)
    let : Algebra K S := Algebra.compHom S (algebraMap K E)
    let : IsScalarTower K E R := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let : IsScalarTower K E S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    apply (G.restrictPoint E S).injective
    change G.restrictPoint E S (Point.extend f (scalarAt E ρ R (p 0))) =
      G.restrictPoint E S (scalarAt E ρ S (Units.map f.toRingHom.toMonoidHom (p 0)))
    rw [G.restrictPoint_natural,scalarAt_spec,scalarAt_spec,scale_extend]
    rfl

theorem scalarLine_eval (ρ : (splitTorus K 1).Hom G) {U : Type} [CommRing U] [Algebra E U]
    (p : (splitTorus E 1).Point U) :
    (⟨p.eval.comp (scalarLine E ρ).pull⟩ : (G.extendField E).Point U) =
      (scalarLine E ρ).hom U (SplitMap.tuple p.eval) := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [(scalarLine E ρ).hom_eval,SplitMap.eval_tuple]
  rfl

def scalar (ρ : (splitTorus K 1).Hom G) : (splitTorus E 1).Hom (G.extendField E) where
  pull := (scalarLine E ρ).pull
  product := by
    intro U _ _ p q
    rw [scalarLine_eval,scalarLine_eval,scalarLine_eval,← map_mul]
    exact congrArg ((scalarLine E ρ).hom U) (map_mul ((torusCoordinates E 1).points U) p q)

theorem scale_scalar (ρ : (splitTorus K 1).Hom G) [Algebra E R] [IsScalarTower K E R]
    (z : Rˣ) : G.restrictPoint E R (scale (scalar E ρ) R z) = scale ρ R z := by
  have h : scale (scalar E ρ) R z = scalarAt E ρ R z := by
    apply (scalarLine_eval E ρ (parameter E R z)).trans
    exact congrArg (scalarAt E ρ R)
      (congrFun (SplitMap.tuple_eval (K := E) (fun _ : Fin 1 => z)) 0)
  rw [h,scalarAt_spec]

theorem start_scalar (ρ : (splitTorus K 1).Hom G) [Algebra E R] [IsScalarTower K E R]
    (z : Rˣ) (w : (G.extendField E).Point R) :
    G.restrictPoint E R (start (scalar E ρ) z w) = start ρ z (G.restrictPoint E R w) := by
  simp only [start,MulAut.conj_apply,map_mul,map_inv,scale_scalar]

end
end PhaseTwo.ABComplement
