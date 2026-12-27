import PhaseTwo.RepDGraph
import PhaseTwo.RepDField

/-!
# Equivalence of principal-open and function-field rational map tests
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
open scoped TensorProduct
open Algebra.TensorProduct

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

variable [IsDomain B] [IsDomain C]

theorem dominant_of_field_rational [Algebra.FiniteType K B] (sep : G.separating)
    (h : FieldRational X Y) : DominantEquivariantRationalMap X Y := by
  obtain ⟨f,hf,he⟩ := h
  let p := IsScalarTower.toAlgHom K C (FractionRing C)
  have hp : Function.Injective p := IsFractionRing.injective C _
  obtain ⟨Z,hZ,hZ'⟩ := product_graph (X := X) (Y := Y) sep f p fun g =>
    ⟨fractionAct Y g,he g,fun c => (fractionAct_base Y g c).symm⟩
  let t := (productMap f p).rangeRestrict
  let i : B →ₐ[K] (productMap f p).range := t.comp includeLeft
  let j : C →ₐ[K] (productMap f p).range := t.comp includeRight
  have hi (b : B) : (i b).val = f b := product_left f p b
  have hj (c : C) : (j c).val = p c := product_right f p c
  have hi' : Function.Injective i :=
    fun b b' h => hf ((hi b).symm.trans ((congrArg Subtype.val h).trans (hi b')))
  have hj' : Function.Injective j :=
    fun c c' h => hp ((hj c).symm.trans ((congrArg Subtype.val h).trans (hj c')))
  apply dominant_of_degree_one i hi' hZ j hj' hZ' (product_graph_generates f p)
  apply (Degree.degree_one_iff j.toRingHom hj').mpr
  intro z
  obtain ⟨a,b,hb,hz⟩ := IsFractionRing.div_surjective C z.val
  have hb' := nonZeroDivisors.ne_zero hb
  refine ⟨a,b,hb',Subtype.ext ?_⟩
  change z.val * (j b).val = (j a).val
  rw [hj,hj]
  exact (eq_div_iff ((map_ne_zero_iff p hp).mpr hb')).mp hz.symm

def FunctionFieldMap (X : G.AlgebraAction B) (Y : G.AlgebraAction C) : Prop :=
  ∃ f : FractionRing B →ₐ[K] FractionRing C,
    ∀ (g : G.Point K) (b : FractionRing B), f (fractionAct X g b) = fractionAct Y g (f b)

theorem field_map_iff : FunctionFieldMap X Y ↔ FieldRational X Y := by
  constructor
  · rintro ⟨f,hf⟩
    let p := IsScalarTower.toAlgHom K B (FractionRing B)
    refine ⟨f.comp p,f.injective.comp (IsFractionRing.injective B _),fun g b => ?_⟩
    exact (congrArg f (fractionAct_base X g b).symm).trans (hf g _)
  rintro ⟨f,hf,he⟩
  let u : FractionRing B →+* FractionRing C := IsFractionRing.lift (g := f.toRingHom) hf
  have hu (b : B) : u (algebraMap B (FractionRing B) b) = f b :=
    IsFractionRing.lift_algebraMap (g := f.toRingHom) hf b
  let l : FractionRing B →ₐ[K] FractionRing C := {
    u with
    commutes' := fun k => by
      change u (algebraMap K (FractionRing B) k) = _
      rw [IsScalarTower.algebraMap_apply K B (FractionRing B),hu,f.commutes] }
  refine ⟨l,fun g b => ?_⟩
  obtain ⟨a,c,_,rfl⟩ := IsFractionRing.div_surjective B b
  change u _ = fractionAct Y g (u _)
  rw [map_div₀,map_div₀,map_div₀,map_div₀,fractionAct_base,fractionAct_base,
    hu,hu,hu,hu,he,he]

theorem dominant_iff_function_field [Algebra.FiniteType K B] (sep : G.separating) :
    DominantEquivariantRationalMap X Y ↔ FunctionFieldMap X Y :=
  (show DominantEquivariantRationalMap X Y ↔ FieldRational X Y from
    ⟨field_rational_of_dominant,dominant_of_field_rational sep⟩).trans field_map_iff.symm

end PhaseTwo.Rep
