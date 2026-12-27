import PhaseTwo.ManuscriptOrbitLieExpansion

/-!
# Finite faithful flatness over the joint constants

A dual family is obtained from the square-free expansion. It includes
a coefficient taking 1 to 1. In particular this argument does not
require an invariant averaging functional on an additive group scheme.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.LieTranslation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


open CharTwo.Lattice CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open CharTwo.Extension.WeylInvolutions CharTwo.Symbol CharTwo.Highest

variable {U : Y.SubgroupEquations} {J H : Subgroup (Y.Point K)} {f : Y.Point K}
    {r : ℕ} {T : Y.Torus r} {t : TorusPoints K r}
    {I : Ideal R} {g : Y.Point R} {v : Y.lie}

open CharTwo.Symbol.Jets
open CharTwo.AstraSprint.Levi CharTwo.Extension.Splitting CharTwo.Extension.FaceData
variable {F : Y.Flag} {d : F.Data} {n : Y.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {FD : D.Flag} {dD : FD.Data} {ι : D.Hom Y} {e : FD.P ≃ₗ[ℤ] F.P}

open _root_.PhaseTwo.ManuscriptLate.ConeDescent
open CharTwo.Extension.FaceCartan CharTwo.Extension Module
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {red : G.Reductive} {y : Null Y} {x : Null G}
    {J₀ : Finset F.P}

open CharTwo.AstraSprint.TheoremD _root_.PhaseTwo.DefectGood
open CharTwo.OrbitOpen

open CharTwo.AffineGroup.Cartier
variable {L : Subalgebra K A} {q : Frame y (minus π F w)} {a : A}

theorem flat_expansion {P Q I : Type} [CommRing P] [CommRing Q] [Algebra P Q] [Fintype I]
    (d : I → Q →ₗ[P] P) (v : I → Q)
    (h : ∀ a : Q, ∑ i, d i a • v i = a) : Module.Finite P Q ∧ OrbitOpen.Flat P Q := by
  constructor
  · let j : Q →ₗ[P] I → P := LinearMap.pi d
    let r : (I → P) →ₗ[P] Q := ∑ i, (LinearMap.proj i).smulRight (v i)
    apply Module.Finite.of_surjective r
    intro a
    refine ⟨j a,?_⟩
    rw [show r = _ from rfl,LinearMap.sum_apply]
    exact h a
  intro M N _ _ _ _ f hf x y hxy
  have he (t : Q ⊗[P] M) : ∑ i, v i ⊗ₜ[P] OrbitOpen.coeff (d i) t = t := by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,TensorProduct.tmul_add,Finset.sum_add_distrib,ha,hb]
    | tmul a b =>
      conv_rhs => lhs; rw [← h a]
      rw [TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [coeff_tmul,TensorProduct.smul_tmul]
  rw [← he x,← he y]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun a => v i ⊗ₜ[P] a) (hf ?_)
  rw [coeff_natural,coeff_natural,hxy]

def fromCone (hL : StableRing q redY L) : Y.Cone →ₐ[K] L :=
  (pull redY y).codRestrict L fun b => hL.lower ⟨b,rfl⟩

def Constants (q : Frame y (minus π F w)) (f : B →ₐ[K] L) : Prop :=
  ∀ a : L, (∀ i, field Y (q.lift i) a.val = 0) ↔ a ∈ f.range

def Generates (f : B →ₐ[K] L) (φ : Y.Cone →ₐ[K] L) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (b : I → Y.Cone) (p : I → L → B),
    ∀ a : L, ∑ i, f (p i a) * φ (b i) = a

variable {f' : B →ₐ[K] L}

omit [Algebra.FiniteType K C] in
theorem finite_fppf (hπ : CentralIsogeny π) (hL : StableRing q redY L)
    (hi : Function.Injective f') (hc : Constants q f') :
    f'.toRingHom.Finite ∧ Fppf f'.toRingHom ∧ Generates f' (fromCone hL) := by
  let := f'.toAlgebra
  let := Algebra.FiniteType.isNoetherianRing K B
  obtain ⟨I,fi,b,p,⟨k,hk⟩,hp,hz,he⟩ := expansion hπ hL Finset.univ
  have he' (i : I) (a : L) : ∃ z : B, (f' z).val = p i a.val := by
    obtain ⟨h,h'⟩ := hp i a.val a.property
    obtain ⟨z,hz⟩ := (hc ⟨_,h⟩).mp fun j => h' j (Finset.mem_univ _)
    exact ⟨z,congrArg Subtype.val hz⟩
  choose t ht using he'
  let d (i : I) : L →ₗ[B] B := {
    toFun := t i
    map_add' a b := by
      apply hi
      apply Subtype.ext
      rw [map_add,Subalgebra.coe_add,ht,ht,ht,Subalgebra.coe_add,map_add]
    map_smul' z a := by
      apply hi
      apply Subtype.ext
      change (f' (t i (z • a))).val = (f' (z * t i a)).val
      have h := (hc (f' z)).mpr ⟨z,rfl⟩
      rw [ht,map_mul,Subalgebra.coe_mul,ht]
      exact hz i _ h a.val }
  have hk' : d k 1 = 1 := by
    apply hi
    apply Subtype.ext
    change (f' (t k 1)).val = (f' 1).val
    rw [ht,map_one,Subalgebra.coe_one,hk]
  have hg (a : L) : ∑ i, f' (t i a) * fromCone hL (b i) = a := by
    apply Subtype.ext
    change L.val (∑ i, f' (t i a) * fromCone hL (b i)) = a.val
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (he a.val a.property)
    change (f' (t i a)).val * pull redY y (b i) = _
    rw [ht]
  have hd (a : L) : ∑ i, d i a • fromCone hL (b i) = a := hg a
  obtain ⟨hm,hf⟩ := flat_expansion d (fromCone hL ∘ b) hd
  have hm' : f'.toRingHom.Finite := hm
  exact ⟨hm',⟨⟨hf,pure_of_split (d k) hk'⟩,
      RingHom.FinitePresentation.of_finiteType.mp hm'.finiteType⟩,I,fi,b,t,hg⟩

end PhaseTwo.ManuscriptOrbit.LieTranslation
