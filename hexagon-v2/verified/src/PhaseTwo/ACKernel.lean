import PhaseTwo.ACTorus

/-!
# The scheme kernel of the simply connected torus map

The character algebra represents its functor of points on arbitrary
commutative test algebras. The actual embedding of the maximal torus
into the given group is included in the map.
-/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge


variable {R U : Type} [CommRing R] [Algebra K R] [CommRing U] [Algebra K U]

def charPoints (K Q R : Type) [Field K] [AddCommGroup Q] [CommRing R] [Algebra K R] :
    (AddMonoidAlgebra K Q →ₐ[K] R) ≃ (Q →+ Additive Rˣ) :=
  (AddMonoidAlgebra.lift K R Q).symm.trans
    (MonoidHom.toHomUnitsMulEquiv.toEquiv.trans MonoidHom.toAdditiveRight)

omit [CharP K 2] [IsAlgClosed K] in
theorem charPoints_apply {Q : Type} [AddCommGroup Q]
    (x : AddMonoidAlgebra K Q →ₐ[K] R) (q : Q) :
    ((charPoints K Q R x q).toMul : R) = x (AddMonoidAlgebra.single q 1) := by
  obtain ⟨f,rfl⟩ := (AddMonoidAlgebra.lift K R Q).surjective x
  rw [AddMonoidAlgebra.lift_single,one_smul]
  unfold charPoints
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

def kernelCoordinates (d : F.Data) (R : Type) [CommRing R]
    (f : KernelChars d →+ Additive Rˣ) (i : Node d) : Rˣ :=
  (f (Submodule.Quotient.mk (Pi.single i 1))).toMul

omit [CharP K 2] [Algebra.FiniteType K A]

omit [IsAlgClosed K] [Algebra K R] in
theorem kernelCoordinates_eval (f : KernelChars d →+ Additive Rˣ) (u : Node d → ℤ) :
    monomials (kernelCoordinates d R f) u = f (Submodule.Quotient.mk u) := by
  let g := f.comp (restriction d).range.mkQ.toAddMonoidHom
  exact (free_basis g u).symm

theorem kernelCoordinates_mem (f : KernelChars d →+ Additive Rˣ) :
    scTorusMap d R (kernelCoordinates d R f) = 1 := by
  rw [scTorusMap_one]
  intro u hu
  rw [LinearMap.mem_ker,kernelCoordinates_eval,(Submodule.Quotient.mk_eq_zero _).mpr hu,map_zero]

def kernelFun (d : F.Data) (R : Type) [CommRing R] [Algebra K R]
    (x : KernelAlgebra d →ₐ[K] R) : {z : Node d → Rˣ // scTorusMap d R z = 1} :=
  ⟨kernelCoordinates d R (charPoints K (KernelChars d) R x),kernelCoordinates_mem _⟩

theorem kernelFun_bijective :
    Function.Bijective (kernelFun d R) := by
  constructor
  · intro x y he
    apply (charPoints K (KernelChars d) R).injective
    ext q
    obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective (restriction d).range q
    have h := congrArg Subtype.val he
    change kernelCoordinates d R (charPoints K (KernelChars d) R x) =
      kernelCoordinates d R (charPoints K (KernelChars d) R y) at h
    rw [← kernelCoordinates_eval,← kernelCoordinates_eval,h]
  · rintro ⟨z,hz⟩
    let f := (restriction d).range.liftQ (monomials z) ((scTorusMap_one z).mp hz)
    obtain ⟨x,hx⟩ := (charPoints K (KernelChars d) R).surjective f.toAddMonoidHom
    refine ⟨x,Subtype.ext ?_⟩
    change kernelCoordinates d R (charPoints K (KernelChars d) R x) = z
    rw [hx]
    funext i
    change (monomials z (Pi.single i 1)).toMul = z i
    rw [monomials_single]
    rfl

theorem kernelFun_natural (e : R →ₐ[K] U) (x : KernelAlgebra d →ₐ[K] R) :
    (kernelFun d U (e.comp x)).val =
      fun i => Units.map e.toRingHom.toMonoidHom ((kernelFun d R x).val i) := by
  funext i
  apply Units.ext
  change ((charPoints K (KernelChars d) U (e.comp x) (Submodule.Quotient.mk
      (Pi.single i 1))).toMul : U) =
    e ((charPoints K (KernelChars d) R x (Submodule.Quotient.mk (Pi.single i 1))).toMul : R)
  rw [charPoints_apply,charPoints_apply,AlgHom.comp_apply]

end
end CharTwo.PhaseTwo.AC
