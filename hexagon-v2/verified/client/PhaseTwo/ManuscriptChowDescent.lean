import PhaseTwo.ManuscriptChowCycles

/-!
# Maps out of Chow groups and zero-cycles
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

variable [Algebra F R] [Algebra F A]

variable (F) (d : Bounds R) {M : Type} [AddCommGroup M]

theorem descend (v : ∀ I, d.bound I → M)
    (small : ∀ I h, d.lower I → v I h = 0)
    (add : ∀ I x h g f, v I h = v (residual I x) g + v (cut I x) f)
    (hom : ∀ I J h g, Joined F I J → v I h = v J g) :
    ∃ φ : Chow F d →ₗ[ℤ] M, ∀ I h, φ (cl F d I h) = v I h := by
  let f : Cycles d →ₗ[ℤ] M := Finsupp.linearCombination ℤ (fun I => v I.val I.property)
  have hv (I) (h) : f (cycle d I h) = v I h := by
    simp only [f,cycle,Finsupp.linearCombination_single,one_smul]
  have h : relations F d ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    intro z hz
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    cases (show Rel F d z from hz) with
    | lower I hi h => rw [hv,small I hi h]
    | split I x hi h₁ h₂ => rw [map_sub,map_add,hv,hv,hv,add I x hi h₁ h₂,sub_self]
    | family I J hi hj e => rw [map_sub,hv,hv,hom I J hi hj e,sub_self]
  exact ⟨(relations F d).liftQ f h, hv⟩

def zeroBounds (F R : Type) [Field F] [CommRing R] [Algebra F R] : Bounds R where
  bound I := Module.Finite F (R ⧸ I)
  lower I := I = ⊤

abbrev CH₀ (F R : Type) [Field F] [CommRing R] [Algebra F R] :=
  Chow F (zeroBounds F R)

abbrev pointClass (I : Ideal R) (h : Module.Finite F (R ⧸ I)) : CH₀ F R :=
  cl F (zeroBounds F R) I h

def codimThree (F R : Type) [Field F] [CommRing R] [Algebra F R] : Bounds R where
  bound I := I = ⊤ ∨ Algebra.trdeg F (R ⧸ I) + 3 ≤ Algebra.trdeg F R
  lower I := I = ⊤ ∨ Algebra.trdeg F (R ⧸ I) + 3 < Algebra.trdeg F R

abbrev CH3 (F R : Type) [Field F] [CommRing R] [Algebra F R] :=
  Chow F (codimThree F R)

end
end PhaseTwo.ManuscriptChow
