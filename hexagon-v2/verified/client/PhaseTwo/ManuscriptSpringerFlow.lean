import PhaseTwo.ManuscriptSpringerCover
import PhaseTwo.ManuscriptSteinbergCoordinates
import CharTwo.LocalTorusHalf

/-!
# Polynomial curves attached to contracting torus conjugations
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

variable [Infinite K] {x y : G.Point K}

def arc (h : x ∈ F.T.rising η) : G.Point K[X] := by
  choose q _ hq using (show F.T.Collapses η x from h)
  refine ⟨{ toFun := q
            map_one' := poly_units_ext (fun z => by rw [hq,map_one,eval_one])
            map_mul' := fun a b => poly_units_ext (fun z => by rw [hq,map_mul,eval_mul,hq,hq])
            map_zero' := poly_units_ext (fun z => by rw [hq,map_zero,eval_zero])
            map_add' := fun a b => poly_units_ext (fun z => by rw [hq,map_add,eval_add,hq,hq])
            commutes' := fun c => poly_units_ext (fun z => by
              rw [hq,Polynomial.algebraMap_eq,eval_C,AlgHom.commutes,Algebra.algebraMap_self_apply]) }⟩

theorem at_unit (h : x ∈ F.T.rising η) (z : Kˣ) :
    specializeAt (z : K) (arc h) = F.T.flow η z x :=
  Point.ext (AlgHom.ext fun a => ((show F.T.Collapses η x from h) a).choose_spec.2 z)

theorem initial (h : x ∈ F.T.rising η) (a : A) : ((arc h).eval a).coeff 0 = G.ε a := by
  rw [coeff_zero_eq_eval_zero]
  exact ((show F.T.Collapses η x from h) a).choose_spec.1

theorem arc_ext {u v : G.Point K[X]}
    (h : ∀ z : Kˣ, specializeAt (z : K) u = specializeAt (z : K) v) : u = v :=
  Point.ext (AlgHom.ext fun a => poly_units_ext fun z =>
    congrArg (fun g : G.Point K => g.eval a) (h z))

theorem arc_mul (hx : x ∈ F.T.rising η) (hy : y ∈ F.T.rising η) :
    arc ((F.T.rising η).mul_mem hx hy) = arc hx * arc hy := by
  apply arc_ext
  intro z
  rw [map_mul,at_unit,at_unit,at_unit,map_mul]

theorem arc_one (F : G.Flag) (η : F.Y) : arc (F.T.rising η).one_mem = 1 := by
  apply arc_ext
  intro z
  rw [map_one,at_unit,map_one]

theorem at_one (h : x ∈ F.T.rising η) : specializeAt 1 (arc h) = x :=
  (at_unit h 1).trans (F.T.flow_one η x)

end
end PhaseTwo.ManuscriptSpringer
