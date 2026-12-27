import PhaseTwo.SpanLieLine
import PhaseTwo.SpanGroupImage

/-! # Identification of the Lie vertex tangent space with the linear span -/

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


/-- Evaluate derivatives on the linear functions on the Lie algebra. -/
def lieDifferential (red : G.Reductive) (x : Null G) :
    tangentSpace (lieOrigin red x) →ₗ[K] G.lie where
  toFun v := ⟨Dual.ofLin G (v.val.comp ((lieRestrict x).toLinearMap.comp G.linearJet)),
    fun a b => by
      change v.val (lieRestrict x (G.linearJet (a*b))) =
        G.ε a * v.val (lieRestrict x (G.linearJet b)) +
        G.ε b * v.val (lieRestrict x (G.linearJet a))
      rw [G.linearJet_product,map_add,map_add,map_smul,map_smul,map_smul,map_smul,
        smul_eq_mul,smul_eq_mul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lieDifferential_apply (red : G.Reductive) (x : Null G)
    (v : tangentSpace (lieOrigin red x)) (f : Module.Dual K G.lie) :
    f (lieDifferential red x v) = v.val (lieRestrict x (G.model.linear f)) := by
  obtain ⟨a,rfl⟩ := G.jetCovector_surjective f
  rfl

theorem lieDifferential_inj (red : G.Reductive) (x : Null G) :
    Function.Injective (lieDifferential red x) := by
  intro v w h
  have he : ∀ a, v.val (lieRestrict x (G.linearJet a)) =
      w.val (lieRestrict x (G.linearJet a)) :=
    fun a => congrArg (fun u : G.lie => u.val.lin a) h
  have hx (i : G.Index) : v.val (lieRestrict x (MvPolynomial.X i)) =
      w.val (lieRestrict x (MvPolynomial.X i)) := by
    rw [← G.linearJet_coordLift,he]
  have h1 {R : Type} [CommRing R] [Algebra K R] {p : R →ₐ[K] K}
      (v : tangentSpace p) : v.val 1 = 0 := by
    have hv := v.property 1 1
    rw [map_one,mul_one,one_mul] at hv
    exact (left_eq_add.mp hv)
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  obtain ⟨p,rfl⟩ := lie_surj x a
  induction p using MvPolynomial.induction_on with
  | C c =>
    change v.val (lieRestrict x (algebraMap K G.Q c)) =
      w.val (lieRestrict x (algebraMap K G.Q c))
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,map_smul,map_smul,h1,h1]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,v.property,w.property,hx,hp]

theorem lie_image (red : G.Reductive) (x : Null G) :
    LinearMap.range (lieDifferential red x) = Submodule.span K (closure x) := by
  rw [closure_span red]
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    apply orbit_test
    intro f hf
    rw [lieDifferential_apply,(lie_zero red x (G.model.linear f)).mpr ?_,map_zero]
    intro g
    rw [G.model.atVector_linear,hf]
  apply orbit_le.mpr
  intro g
  refine ⟨lieVelocity red x g,Subtype.ext (Dual.ext fun a => ?_)⟩
  change (lieRay red x g (lieRestrict x (G.linearJet a))).coeff 1 = _
  rw [lieRay_apply,G.linearJet_apply,lieLine_linear,coeff_mul_X,coeff_C_zero]
  rfl

theorem group_lower (red : G.Reductive) (x : Null G) :
    Submodule.span K (closure x) ≤ LinearMap.range (groupDifferential red x) := by
  rw [group_image,closure_span red]
  exact lower red x

theorem if_all_roots (red : G.Reductive) (x : Null G) {p : d.RootGroups} (hp : p.RootSpaces)
    (h : RootVectors p (orbitSpan x.val)) :
    LinearMap.range (groupDifferential red x) = Submodule.span K (closure x) := by
  apply le_antisymm _ (group_lower red x)
  rw [group_image,closure_span red]
  exact (orbit_tangent_le (expPoint red x).property).trans
    (h.contains (orbit_stable x.val) red hp)

end
end PhaseTwo.Span
