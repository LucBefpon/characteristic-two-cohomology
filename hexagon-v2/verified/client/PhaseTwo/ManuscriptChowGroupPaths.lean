import PhaseTwo.ManuscriptChowConnect
import PhaseTwo.ManuscriptChowTranslate

/-!
# Dense polynomially connected points after extension of scalars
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

open Polynomial Motion
open _root_.PhaseTwo.DerivedCover

def constant (F : Type) [Field F] [Algebra k F] (g : G.Point k) : F ⊗[k] A →ₐ[F] F :=
  values F (base F g)

theorem constant_apply (g : G.Point k) (s : F ⊗[k] A) :
    constant F g s = specialize F g s := rfl

theorem constant_one (G : AffineGroup k A) :
    constant F (1 : G.Point k) = (G.extendField F).ε := by
  change values F (base F (1 : G.Point k)) = _
  rw [base_one]
  have e : (G.restrictPoint F F).symm 1 = 1 := map_one _
  apply Scalar.ext
  intro a
  rw [values_tmul,map_one,one_mul,← G.restrictPoint_symm_one F F 1 a,e]
  rfl

def scalarPath (F : Type) [Field F] [Algebra k F] (x : G.Point k[X]) :
    F ⊗[k] A →ₐ[F] F[X] :=
  Scalar.extend F ((mapAlgHom (Algebra.ofId k F)).comp x.eval)

theorem scalarPath_at (x : G.Point k[X]) (t : k) :
    atPoint (scalarPath F x) (algebraMap k F t) = constant F (Point.specializeAt t x) := by
  apply Scalar.ext
  intro a
  unfold atPoint scalarPath constant
  rw [AlgHom.comp_apply,Scalar.extend_one,AlgHom.comp_apply,values_tmul,map_one,one_mul]
  change ((x.eval a).map (algebraMap k F)).eval (algebraMap k F t) =
    algebraMap k F ((Point.specializeAt t x).eval a)
  rw [eval_map_apply,Point.specializeAt_eval]

variable [IsAlgClosed k] [CharP k 2] [Algebra.FiniteType k A] {T : G.Flag} {d : T.Data}

theorem paths (F : Type) [Field F] [Algebra k F] (hs : Semisimple G) (p : d.RootGroups) :
    ∃ S : Paths F (F ⊗[k] A), (G.extendField F).ε ∈ S.points := by
  refine ⟨⟨Set.range (constant F (G := G)),?_,?_⟩,1,constant_one G⟩
  · intro s hs'
    by_contra! hh
    apply hs'
    apply (G.separating_of_smooth hs.reductive.smooth).specialize_ext
    intro g
    rw [map_zero,← constant_apply]
    exact hh _ ⟨g,rfl⟩
  rintro _ ⟨g,rfl⟩ _ ⟨h,rfl⟩
  obtain ⟨x,hx,hy⟩ := connect hs p g h
  refine ⟨scalarPath F x,?_,?_⟩
  · simpa only [map_zero,hx] using scalarPath_at (F := F) x 0
  simpa only [map_one,hy] using scalarPath_at (F := F) x 1

end
end PhaseTwo.ManuscriptChow
