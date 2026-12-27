import TargetBridgeImmersion
import TargetBridgeImage

/-! Transport an affine chart through a surjective open immersion.
The new coordinates are the actual sheaf pullbacks on the preimage. -/
noncomputable section
namespace JointEight
open TopologicalSpace Char2Atlas TargetBridge TargetBridge.LRS
set_option autoImplicit false

variable {K R Y Z : Type} [Field K] [CommRing R] [Algebra K R]
    [TopologicalSpace Y] [TopologicalSpace Z] {P : LRS K Y} {S : LRS K Z}
    {f : Hom P S} (hf : f.IsOpenImmersion) (hs : Function.Surjective f.pt)
    {U : Opens Z}

def underlying : Y ≃ₜ Z :=
  (Equiv.ofBijective f.pt ⟨hf.emb.injective,hs⟩).toHomeomorphOfContinuousOpen
    f.cont hf.emb.isOpenMap

def overOpen (U : Opens Z) : preimage f.cont U ≃ₜ U :=
  let e := underlying hf hs
  { toFun x := ⟨f.pt x.val,x.property⟩
    invFun z := ⟨e.symm z.val,show e (e.symm z.val) ∈ U from
      (e.apply_symm_apply z.val).symm ▸ z.property⟩
    left_inv x := Subtype.ext (e.symm_apply_apply x.val)
    right_inv z := Subtype.ext (e.apply_symm_apply z.val)
    continuous_toFun := (f.cont.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

def pullChart (c : Chart S R U) : Chart P R (preimage f.cont U) where
  spec := (overOpen hf hs U).trans c.spec
  coord := (f.pull U).comp c.coord
  loc x := by
    let z := overOpen hf hs U x
    let u := (P.germ x.property).comp ((f.pull U).comp c.coord)
    let := (c.eval z).toRingHom.toAlgebra
    let := u.toRingHom.toAlgebra
    let : IsLocalization.AtPrime (S.stalk z.val) (c.spec z).asIdeal := c.loc z
    let e := AlgEquiv.ofBijective (f.map x.val) (hf.iso x.val)
    let v : S.stalk z.val ≃ₐ[R] P.stalk x.val :=
      AlgEquiv.ofRingEquiv (f := e.toRingEquiv)
        (fun r => (f.pull_germ x.val z.property (c.coord r)).symm)
    exact IsLocalization.isLocalization_of_algEquiv (c.spec z).asIdeal.primeCompl v

include hf hs in
theorem pullChart_nonempty (c : Chart S R U) [IsDomain R] :
    (preimage f.cont U : Set Y).Nonempty :=
  let x := (pullChart hf hs c).spec.symm ⊥
  ⟨x.val,x.property⟩

#print axioms overOpen
#print axioms pullChart
#print axioms pullChart_nonempty
end JointEight
end
