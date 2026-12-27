import PhaseTwo.SpanOrbit

/-! # The differential into the ambient group at the vertex -/

namespace PhaseTwo.Span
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
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank


def groupOne (red : G.Reductive) (x : Null G) : GroupCoord red x →ₐ[K] K :=
  AlgHom.liftOfSurjective (groupRestrict red x) (group_surj red x) G.ε
    (fun f hf => show G.ε f = 0 by
      rw [← path_constant red x,group_path_zero red x hf,coeff_zero])

theorem groupOne_apply (red : G.Reductive) (x : Null G) (f : A) :
    groupOne red x (groupRestrict red x f) = G.ε f :=
  AlgHom.liftOfSurjective_apply _ _ _ _ _

def groupDifferential (red : G.Reductive) (x : Null G) :
    tangentSpace (groupOne red x) →ₗ[K] G.lie where
  toFun v := ⟨Dual.ofLin G (v.val.comp (groupRestrict red x).toLinearMap), fun a b => by
    change v.val (groupRestrict red x (a*b)) =
      G.ε a * v.val (groupRestrict red x b) + G.ε b * v.val (groupRestrict red x a)
    rw [map_mul,v.property,groupOne_apply,groupOne_apply]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem groupDifferential_inj (red : G.Reductive) (x : Null G) :
    Function.Injective (groupDifferential red x) := by
  intro v w he
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  obtain ⟨a,rfl⟩ := group_surj red x b
  exact congrArg (fun u : G.lie => u.val.lin a) he

theorem group_image (red : G.Reductive) (x : Null G) :
    LinearMap.range (groupDifferential red x) = groupTangent (expPoint red x).val := by
  ext v
  constructor
  · rintro ⟨w,rfl⟩ f hf
    change w.val (groupRestrict red x f) = 0
    rw [(group_zero red x f).mpr (fun g => hf _ ⟨g,rfl⟩),map_zero]
  intro hv
  have h : LinearMap.ker (groupRestrict red x).toLinearMap ≤ LinearMap.ker v.val.lin := by
    intro a ha
    apply hv
    rintro _ ⟨g,rfl⟩
    exact (group_zero red x a).mp ha g
  let w := LinearMap.liftOfSurjective (f := (groupRestrict red x).toLinearMap)
    (group_surj red x) ⟨v.val.lin,h⟩
  have hw : ∀ f, w (groupRestrict red x f) = v.val.lin f :=
    fun _ => LinearMap.equivOfSurjective_apply _ h
  have hmem : w ∈ tangentSpace (groupOne red x) := by
    intro b c
    obtain ⟨f,rfl⟩ := group_surj red x b
    obtain ⟨g,rfl⟩ := group_surj red x c
    rw [← map_mul,hw,hw,hw,groupOne_apply,groupOne_apply,v.property]
  exact ⟨⟨w,hmem⟩,Subtype.ext (Dual.ext hw)⟩

end
end PhaseTwo.Span
