import PhaseTwo.OrbitActual
import PhaseTwo.RepRank
import CharTwo.DegreeMiddle

/-!
# The two paired orbit closures have the same invariant field degree

The ambient orbit maps and the orbit maps on the two actual quotient
rings have the same differential kernels. This lets the dense-orbit
degree formula use the ambient differential ranks without smoothness
or separability hypotheses on the orbits.
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Symbol CharTwo.Extension.TangentAndRees CharTwo.ExtensionA204.FaceAndDoubleRees
open CharTwo.Extension.IntrinsicOrder PhaseTwo.Orbit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

section Model

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {y : B →ₐ[K] K} {Y : G.AlgebraAction C} {z : C →ₐ[K] K}
    {π : B →ₐ[K] C}

theorem model_rank (m : Model X y Y z π) :
    Module.finrank K (Y.orbitDifferential z).range =
      Module.finrank K (X.orbitDifferential y).range := by
  have he : (Y.orbitDifferential z).ker = (X.orbitDifferential y).ker := by
    have hp (v : G.lie) (b : B) :
        Y.orbitDifferential z v (π b) = X.orbitDifferential y v b := by
      rw [orbitDifferential_apply,Equivariant.on_rep m.equiv,m.base,orbitDifferential_apply]
    ext v
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro hv
      ext b
      rw [← hp,hv]
      rfl
    intro hv
    ext c
    obtain ⟨b,rfl⟩ := m.onto c
    rw [hp,hv]
    rfl
  exact (((Y.orbitDifferential z).quotKerEquivRange.symm.trans
    (Submodule.quotEquivOfEq _ _ he)).trans
      (X.orbitDifferential y).quotKerEquivRange).finrank_eq

theorem model_degree [CharP K 2] [Algebra.FiniteType K A] [IsDomain C]
    (m : Model X y Y z π) (sep : G.separating) :
    Degree.degree Y.firstInvariants.val.toRingHom Subtype.val_injective =
      2 ^ Module.finrank K (X.orbitDifferential y).range := by
  rw [← model_rank m]
  apply Y.dense_first_degree z
  intro a ha
  apply m.inj
  apply sep
  intro g
  rw [ha,map_zero,map_zero]

end Model

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem paired_degree (red : G.Reductive) (x : Null G) :
    letI := group_domain red x
    letI := coord_domain red x
    Degree.degree (groupRing red x).val.toRingHom Subtype.val_injective =
      Degree.degree (lieRing red x).val.toRingHom Subtype.val_injective := by
  let := group_domain red x
  let := coord_domain red x
  let sep := G.separating_of_smooth red.smooth
  exact (model_degree (group_model red x) sep).trans
    ((congrArg (fun n : ℕ => 2 ^ n) (Rep.orbit_differential_rank red x)).trans
      (model_degree (cone_model red.smooth x.property) sep).symm)

end
end PhaseTwo.Multiplicity
