import PhaseTwo.RepJointDegree
import PhaseTwo.DefectGoodNormalization
import CharTwo.IntegralPower

/-!
# Normalizing arbitrary orbit closures by infinitesimal stabilizers

The degree argument needs only the image of Lie invariants and
generic differential rank. The square bound supplies finiteness
directly by restriction of scalars along Frobenius.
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

theorem finite_of_squares [Algebra.FiniteType K B] [IsDomain C] (i : B →ₐ[K] C)
    (hi : Function.Injective i) (hs : Local.Squares i.toRingHom) : i.toRingHom.Finite := by
  let := Function.Injective.isDomain i hi
  let := Algebra.FiniteType.isNoetherianRing K B
  let : CharP B 2 := charP_of_injective_ringHom (algebraMap K B).injective _
  let : CharP C 2 := charP_of_injective_ringHom (algebraMap K C).injective _
  let e := AlgEquiv.ofInjective i hi
  let k : C →+* i.range := (frobenius C 2).codRestrict i.range (fun c => hs c)
  let g := e.symm.toRingHom.comp k
  have hg (c : C) : i (g c) = c ^ 2 := congrArg Subtype.val (e.apply_symm_apply (k c))
  have hj : Function.Injective g := by
    intro x y h
    apply frobenius_inj C 2
    exact (hg x).symm.trans ((congrArg i h).trans (hg y))
  have he : g.comp i.toRingHom = iterateFrobenius B 2 1 := by
    apply RingHom.ext
    intro b
    apply hi
    rw [RingHom.comp_apply,hg,iterateFrobenius_def,pow_one,map_pow]
    rfl
  apply Normalization.finite_of_injection (g := g) _ hj
  rw [he]
  exact Normalization.finite_power K 1

theorem chain_normalizes [Algebra.FiniteType K B] (red : G.Reductive) (hX : Chain X x) :
    Normalizes X (modelAction X x red.smooth) (inclusion X x red.smooth) := by
  let := red.domain
  let := red.normal
  let := Function.Injective.isDomain _ hX.injective
  let i := inclusion X x red.smooth
  have hi : Function.Injective i := fun _ _ he => hX.injective (congrArg Subtype.val he)
  have hs : Local.Squares i.toRingHom := by
    intro a
    have hm : a.val ^ 2 ∈ ((X.orbitAt x).comp X.lieInvariants.val).range :=
      (Set.ext_iff.mp hX.equality _).mpr ⟨a.val,a.property.1,rfl⟩
    obtain ⟨b,hb⟩ := hm
    exact ⟨b.val,Subtype.ext hb⟩
  have he : X.Equivariant (modelAction X x red.smooth) i :=
    _root_.PhaseTwo.DefectGood.inclusion_equivariant (G := G) (B := B) X x red.smooth
  have hJ : _root_.PhaseTwo.DefectGood.model X x ≤ G.rightInvariants (X.stabilizer x) :=
    fun _ ha => ha.1
  have horb : (modelAction X x red.smooth).orbitAt (modelPoint X x) =
      (_root_.PhaseTwo.DefectGood.model X x).val := stationary_orbit red.smooth (X.stabilizer x) (X.orbitDifferential x).ker
  have hdeg := leg_degree (i := i) red hX horb hJ (fun _ => rfl) he (model_kernel X x red.smooth)
  exact ⟨inferInstance,inferInstance,stationary_normal _ _,hi,he,
    finite_of_squares i hi hs,hs,(Degree.degree_one_iff _ hi).mp hdeg⟩


end PhaseTwo.Rep
