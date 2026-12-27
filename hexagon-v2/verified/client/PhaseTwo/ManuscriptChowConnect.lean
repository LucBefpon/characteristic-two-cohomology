import PhaseTwo.DerivedCoverSemisimpleDef
import PhaseTwo.DerivedGenerators
import CharTwo.CascadePath

/-!
# Polynomial paths between points of a semisimple group
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open AffineGroup
variable {k : Type} [Field k] [Algebra k A] [Algebra k F] {G : AffineGroup k A}

open Polynomial
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.Derived

def endpoints (G : AffineGroup k A) : Subgroup (G.Point k) :=
  (MonoidHom.ker (Point.specializeAt (0 : k))).map (Point.specializeAt 1)

variable [IsAlgClosed k] [CharP k 2] [Algebra.FiniteType k A] {T : G.Flag} {d : T.Data}

omit [CharP k 2] [Algebra.FiniteType k A] in
theorem end_root {a : T.P} (p : T.Parameter a) (t : k) : p.u t ∈ endpoints G := by
  let x : G.Point k[X] := Point.extend (aeval (X * C t)) p.path
  have hx (s : k) : Point.specializeAt s x = p.u (s * t) := by
    rw [← p.path_at]
    apply Point.ext
    apply AlgHom.ext
    intro a
    rw [Point.specializeAt_eval, Point.specializeAt_eval]
    change ((p.path.eval a).comp (X * C t)).eval s = _
    rw [eval_comp,eval_mul,eval_X,eval_C]
  refine ⟨x,MonoidHom.mem_ker.mpr ?_,?_⟩
  · rw [hx,zero_mul,p.zero]
  rw [hx,one_mul]

theorem connect (hs : Semisimple G) (p : d.RootGroups) (g h : G.Point k) :
    ∃ x : G.Point k[X], Point.specializeAt 0 x = g ∧ Point.specializeAt 1 x = h := by
  have le : simpleGroup p ≤ endpoints G := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,ha,_,t,rfl|rfl⟩
    · exact end_root _ _
    exact end_root _ _
  rw [simple_eq hs.reductive p, hs.perfect] at le
  obtain ⟨x,hx,h1⟩ := le (show g⁻¹ * h ∈ (⊤ : Subgroup (G.Point k)) from trivial)
  have h0 := MonoidHom.mem_ker.mp hx
  have he (s : k) : Point.specializeAt s (base k[X] g) = g := extend_base g _
  refine ⟨base k[X] g * x,?_,?_⟩
  · rw [map_mul,he,h0,mul_one]
  rw [map_mul,he,h1,mul_inv_cancel_left]

end
end PhaseTwo.ManuscriptChow
