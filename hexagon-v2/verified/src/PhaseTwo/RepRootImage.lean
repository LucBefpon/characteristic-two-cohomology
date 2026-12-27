import PhaseTwo.RepRootPoint

/-!
# Good intermediate rings in reduced orbit coordinates
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit
open Module

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {x : B →ₐ[K] K} {Y : G.AlgebraAction C} {y : C →ₐ[K] K}
open _root_.PhaseTwo.DefectGood
open CharTwo.Vertex CharTwo.Symbol CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open scoped Classical

variable {J : Finset F.P} {w : F.P ≃ₗ[ℤ] F.P}

theorem intermediate_image [Algebra.FiniteType K B] (red : G.Reductive)
    (hX : _root_.PhaseTwo.Orbit.Chain X x) (hb : X.OrbitBounds x (AlgHom.id K X.firstInvariants))
    {i : B →ₐ[K] C} (h : Intermediate X Y i) :
    ∃ f : C →ₐ[K] Untwist K X.firstInvariants, Function.Injective f ∧
      (∀ g c, f (Y.act g c) = (firstUntwist X red.smooth).act g (f c)) ∧
      (∀ b : Untwist K X.firstInvariants, b ^ 2 ∈ f.toLinearMap.range) ∧
      ∀ v ∈ (X.orbitDifferential x).ker, ∀ b ∈ f.toLinearMap.range,
        (firstUntwist X red.smooth).orbitDifferential (rootPoint X x red.smooth) v b = 0 := by
  obtain ⟨k,hk,hki,hke⟩ := intermediate_embedding h (chain_normalizes red hX)
  let e := hb.rootEquiv red.smooth
  let j := Subalgebra.inclusion (show _root_.PhaseTwo.DefectGood.model X x ≤
    G.rightInvariants (X.stabilizer x) from fun _ ha => ha.1)
  let f := e.symm.toAlgHom.comp (j.comp k)
  have he (c : C) : rootPull X x red.smooth (f c) = (k c).val :=
    congrArg Subtype.val (e.apply_symm_apply (j (k c)))
  have hinj : Function.Injective (rootPull X x red.smooth) :=
    X.orbitRoot_injective x _ red.smooth hb.detect
  refine ⟨f,fun a b hab => hk (Subtype.ext ((he a).symm.trans
    ((congrArg (rootPull X x red.smooth) hab).trans (he b)))),?_,?_,?_⟩
  · intro g c
    apply hinj
    rw [he,hke,rootPull_act,he,modelAction,stationary_act]
  · intro b
    refine ⟨i b.val.val,hinj ?_⟩
    change rootPull X x red.smooth (f (i b.val.val)) = _
    rw [he,hki,map_pow,rootPull_sq]
    rfl
  rintro v hv _ ⟨c,rfl⟩
  rw [orbitDifferential_inverse,rootPoint_orbit,Cartier.tangent_inv,
    ← Cartier.field_counit (G.separating_of_smooth red.smooth),AlgHom.toLinearMap_apply,he,
    (k c).property.2 v hv,map_zero]

theorem good_detects [Algebra.FiniteType K B] (red : G.Reductive)
    (hX : _root_.PhaseTwo.Orbit.Chain X x) (hb : X.OrbitBounds x (AlgHom.id K X.firstInvariants))
    (hd : X.BorelDetects x F)
    (u : Upper d J (firstUntwist X red.smooth)) (e : Rows d J (firstUntwist X red.smooth))
    (hj : OppositionStable d J) (h : GoodIntermediate d X) :
    ∀ v ∈ (X.orbitDifferential x).ker,
      (∀ a : F.P, d.weightProj a v ≠ 0 → a ∈ outRoots d J) → v = 0 := by
  obtain ⟨R,_,_,Z,i,h,⟨Q⟩⟩ := h
  obtain ⟨f,hf,he,hs,hk⟩ := intermediate_image red hX hb h
  have ht : Weights.Stable (firstUntwist X red.smooth).rep.onPoints f.toLinearMap.range := by
    rintro g _ ⟨c,rfl⟩
    rw [act_rep]
    exact ⟨_,he g c⟩
  obtain ⟨hex,_⟩ := d.orbit_expansion red
  have hfull := full_slots u e f.toLinearMap hf he (d.orderSectionData red) hex
    (d.nabla_any_finite red) Q
  have hz := rootPoint_detects red.smooth hd
  intro v hv ha
  exact detects_unipotent ht hfull hs (rootPoint X x red.smooth)
    (fun i => high_eval red hz (faceLine_highest u i) (faceLine_ne u i)) red hj ha (hk v hv)


end PhaseTwo.Rep
