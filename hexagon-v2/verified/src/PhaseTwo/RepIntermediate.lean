import PhaseTwo.RepGood

/-!
# Integral birational intermediate rings of an orbit closure

Every such equivariant extension embeds in the normalization, compatibly
with the given action. In particular it embeds in the stationary model at
any orbit point.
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

structure Intermediate (X : G.AlgebraAction B) (Y : G.AlgebraAction C)
    (i : B →ₐ[K] C) : Prop where
  target : IsDomain C
  injective : Function.Injective i
  equivariant : X.Equivariant Y i
  birational : ∀ c : C, ∃ a b : B, b ≠ 0 ∧ c * i b = i a
  integral : ∀ c : C, letI := i.toAlgebra; IsIntegral B c

def GoodIntermediate (d : F.Data) (X : G.AlgebraAction B) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (Z : G.AlgebraAction R) (i : B →ₐ[K] R),
    Intermediate X Z i ∧ Nonempty (d.GoodFiltration Z)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem intermediate_of_normalization (h : GoodNormalization d X) : GoodIntermediate d X := by
  obtain ⟨R,_,_,Z,i,hi,hz⟩ := h
  exact ⟨R,inferInstance,inferInstance,Z,i,
    ⟨hi.target,hi.injective,hi.equivariant,hi.birational,hi.integral⟩,hz⟩

variable {i : B →ₐ[K] C} {D : Type} [CommRing D] [Algebra K D]
    {Z : G.AlgebraAction D} {j : B →ₐ[K] D}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem intermediate_integral [IsDomain B] (h : Intermediate X Y i) :
    ∃ k : C →ₐ[K] integralClosure B (FractionRing B), Function.Injective k ∧
      ∀ b, k (i b) = algebraMap B _ b := by
  let := h.target
  let f := Degree.fieldMap i.toRingHom h.injective
  have hf : Function.Bijective f := (Degree.degree_one _ h.injective).mp
    ((Degree.degree_one_iff _ h.injective).mpr h.birational)
  let e := RingEquiv.ofBijective f hf
  let t := e.symm.toRingHom.comp (algebraMap C (FractionRing C))
  have ht (b : B) : t (i b) = algebraMap B (FractionRing B) b := by
    apply e.injective
    exact (e.apply_symm_apply _).trans (Degree.fieldMap_apply _ h.injective b).symm
  have hint : ∀ c, t c ∈ integralClosure B (FractionRing B) := by
    intro c
    let := i.toAlgebra
    let t' : C →ₐ[B] FractionRing B := { t with commutes' := ht }
    exact (h.integral c).map t'
  let k : C →ₐ[K] integralClosure B (FractionRing B) := {
    t.codRestrict _ hint with
    commutes' := by
      intro a
      apply Subtype.ext
      change t (algebraMap K C a) = algebraMap K (FractionRing B) a
      rw [← i.commutes a,ht,← IsScalarTower.algebraMap_apply] }
  exact ⟨k,fun _ _ he => (e.symm.injective.comp (IsFractionRing.injective C (FractionRing C)))
    (congrArg Subtype.val he),fun b => Subtype.ext (ht b)⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem intermediate_embedding (h : Intermediate X Y i) (n : Normalizes X Z j) :
    ∃ f : C →ₐ[K] D, Function.Injective f ∧ (∀ b, f (i b) = j b) ∧
      ∀ g y, f (Y.act g y) = Z.act g (f y) := by
  let := n.domain
  let := n.target
  obtain ⟨k,hk,hki⟩ := intermediate_integral h
  obtain ⟨e,he⟩ := normalization_equiv n
  let f := e.toAlgHom.comp k
  have hf (b : B) : f (i b) = j b := (congrArg e (hki b)).trans (he b)
  refine ⟨f,e.injective.comp hk,hf,fun g y => ?_⟩
  obtain ⟨a,b,hb,hy⟩ := h.birational y
  have hb' : Z.act g (j b) ≠ 0 := by
    intro hz
    have hv := congrArg (Z.act g⁻¹) hz
    rw [← AlgHom.comp_apply,← act_mul,inv_mul_cancel,act_one,AlgHom.id_apply,map_zero] at hv
    exact hb (n.injective (hv.trans (map_zero _).symm))
  apply mul_right_cancel₀ hb'
  have h1 : f (Y.act g (i b)) = Z.act g (j b) := by
    rw [Equivariant.on_act h.equivariant,hf,Equivariant.on_act n.equivariant]
  rw [← h1,← map_mul,← map_mul,hy,Equivariant.on_act h.equivariant,hf,h1,← map_mul,
    ← hf b,← map_mul,hy,hf,Equivariant.on_act n.equivariant]


end PhaseTwo.Rep
