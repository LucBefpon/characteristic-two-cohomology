import PhaseTwo.ManuscriptVolumePerfect
import CharTwo.VertexCoind

/-!
# Transitivity of perfect multiplication pairings
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}

open CharTwo.Vertex CharTwo.Vertex.Injective
variable {P B R : Type} [CommRing P] [CommRing B] [CommRing R]
    [Algebra P B] [Algebra B R] [Algebra P R] [IsScalarTower P B R]

theorem perfect_iff {f : R →ₗ[B] B} : Perfect f ↔
    Function.Bijective (Coind.adjoint (A := R) f) := by
  rw [Function.bijective_iff_existsUnique]
  constructor
  · intro h g
    obtain ⟨a,ha,hu⟩ := h g.lin
    refine ⟨a,Coind.ext (fun z => ?_),?_⟩
    · change f (z*a) = g z
      rw [mul_comm]
      exact ha z
    intro x hx
    exact hu x fun z => by rw [mul_comm]; exact congrArg (fun h => h z) hx
  intro h g
  obtain ⟨a,ha,hu⟩ := h (Coind.ofLin g)
  refine ⟨a,fun z => ?_,?_⟩
  · rw [mul_comm]
    exact congrArg (fun h => h z) ha
  intro x hx
  refine hu x (Coind.ext fun z => ?_)
  change f (z*x) = g z
  rw [mul_comm,hx]

def Perfect.equiv {f : R →ₗ[B] B} (h : Perfect f) : R ≃ₗ[R] Coind B R B :=
  LinearEquiv.ofBijective _ (perfect_iff.mp h)

theorem Perfect.equiv_apply {f : R →ₗ[B] B} (h : Perfect f) (x y : R) :
    h.equiv x y = f (y*x) := rfl

theorem Perfect.trans {f : R →ₗ[B] B} {u : B →ₗ[P] P}
    (hf : Perfect f) (hu : Perfect u) : Perfect (u.comp (f.restrictScalars P)) := by
  intro g
  let v := hu.equiv.symm.toLinearMap.comp (Coind.adjoint (A := B) g)
  have he (z : R) (b : B) : u (b * v z) = g (b • z) := by
    rw [← hu.equiv_apply]
    change hu.equiv (hu.equiv.symm _) b = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  obtain ⟨a,ha,ha'⟩ := hf v
  refine ⟨a,fun z => ?_,?_⟩
  · change u (f (a*z)) = g z
    rw [ha]
    simpa only [one_mul,one_smul] using he z 1
  intro x hx
  refine ha' x fun z => hu.equiv.injective (Coind.ext fun b => ?_)
  rw [hu.equiv_apply,hu.equiv_apply,he]
  have h := hx (b • z)
  change u (f (x * (b • z))) = g (b • z) at h
  rw [mul_smul_comm,map_smul,smul_eq_mul] at h
  exact h

end
end PhaseTwo.ManuscriptVolume
