import CharTwo.VertexStageCoaction
import CharTwo.VertexStageVary
import CharTwo.VertexTorusProjection

/-!
# Duals of finite-dimensional rational representations

Apply the regular orbit criterion to the point action on the dual,
using finitely many basis evaluations. Pullbacks are rational maps.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open AffineGroup
set_option autoImplicit false
variable {K A M N : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

theorem finite_of_dual [Module.Finite K (Module.Dual K M)] : Module.Finite K M := by
  let e := Module.Dual.eval K M
  refine Module.Finite.of_injective e ((injective_iff_map_eq_zero _).mpr ?_)
  intro x hx
  by_contra hn
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero K hn
  exact hf (LinearMap.congr_fun hx f)

variable [Module.Finite K M] (hd : G.separating) (V : G.Representation M)

theorem dual_regular (w : Module.Dual K M) :
    Regular (fun g => Torus.testDual V.onPoints g w) := by
  let b := Module.finBasis K M
  let t : Module.Dual K M →ₗ[K] Fin (Module.finrank K M) → K := {
    toFun f i := f (b i)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have ht : Function.Injective t := fun _ _ e => b.ext (congrFun e)
  exact Regular.inject t ht (Regular.pi fun i => ((Regular.orbit V (b i)).inverse.map w))

def contra : G.Representation (Module.Dual K M) :=
  (rational hd (Torus.testDual V.onPoints) (dual_regular V)).exists.choose

theorem contra_point (g : G.Point K) (f : Module.Dual K M) (x : M) :
    (contra hd V).onPoints g f x = f (V.onPoints g⁻¹ x) :=
  LinearMap.congr_fun ((rational hd (Torus.testDual V.onPoints)
    (dual_regular V)).exists.choose_spec g f) x

theorem contra_map [Module.Finite K N] (W : G.Representation N) (f : M →ₗ[K] N)
    (hf : V.TestMap W f) : (contra hd W).TestMap (contra hd V) f.dualMap := by
  apply test hd
  intro g w
  apply LinearMap.ext
  intro x
  rw [contra_point,LinearMap.dualMap_apply,LinearMap.dualMap_apply,contra_point,
    (Representation.intertwines_points hd _ _ _).mp ((Representation.intertwines_test _ _ _).mpr hf)]

end
end CharTwo.Canonical.Stage
