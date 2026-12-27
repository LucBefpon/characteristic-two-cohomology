import PhaseTwo.ManuscriptOrbitLieAction

/-!
# Torsors for the additive first Frobenius kernel

Over any test algebra, two points over the same base point differ by
a unique central translation. Each translation has a unique lift
even on the normalization, since the algebra is generated over
the fixed functions by the ambient coordinates.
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

variable {f' : B →ₐ[K] L} {φ : Y.Cone →ₐ[K] L}
    {u : Module.Dual K Y.lie →ₗ[K] R}

structure Torsor (V : Submodule K Y.lie) (φ : Y.Cone →ₐ[K] L) (f : B →ₐ[K] L) : Prop where
  finite : f.toRingHom.Finite
  fppf : Fppf f.toRingHom
  generated : Generates f φ
  translate : ∀ {R : Type} [CommRing R] [Algebra K R]
    (p : L →ₐ[K] R) (u : Module.Dual K Y.lie →ₗ[K] R), first V u →
      ∃! p' : L →ₐ[K] R, values (p'.comp φ) = values (p.comp φ) + u ∧ p'.comp f = p.comp f
  transit : ∀ {R : Type} [CommRing R] [Algebra K R] (p p' : L →ₐ[K] R),
    p'.comp f = p.comp f → ∃! u, first V u ∧ values (p'.comp φ) = values (p.comp φ) + u

omit [IsAlgClosed K] [Algebra.FiniteType K B] in
theorem Generates.ext (hg : Generates f' φ) {p p' : L →ₐ[K] R} (he : p'.comp f' = p.comp f')
    (hv : values (p'.comp φ) = values (p.comp φ)) : p' = p := by
  obtain ⟨I,fi,b,t,h⟩ := hg
  apply AlgHom.ext
  intro a
  rw [← h a,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun he (t i a))
    (DFunLike.congr_fun (values_ext hv) (b i))

omit [Algebra.FiniteType K B] [Algebra.FiniteType K C] in
theorem transit (hπ : CentralIsogeny π) (hL : StableRing q redY L)
    (hc : Constants q f') {p p' : L →ₐ[K] R} (he : p'.comp f' = p.comp f') :
    first (minus π F w) (values (p'.comp (fromCone hL)) - values (p.comp (fromCone hL))) := by
  have h (a : L) (ha : ∀ i, field Y (q.lift i) a.val = 0) : p' a = p a := by
    obtain ⟨b,rfl⟩ := (hc _).mp ha
    exact DFunLike.congr_fun he b
  rw [first_equations]
  constructor
  · intro b hb
    rw [LinearMap.sub_apply,sub_eq_zero]
    apply h
    intro i
    change field Y (q.lift i) (linearValue redY y b) = 0
    rw [field_linear redY hπ (q.mem i).1,hb _ (q.mem i),map_zero]
  intro b
  let a := fromCone hL (Y.polyD.restrict (Y.model.linear b))
  change (p' a - p a)^2 = 0
  rw [sub_eq_add_neg,AffineGroup.add_sq K,neg_sq,← map_pow p',← map_pow p,
    h _ (fun _ => field_sq_zero _ a.val),CharTwo.twice K]

omit [Algebra.FiniteType K C] in
theorem torsor (hπ : CentralIsogeny π) (hL : StableRing q redY L)
    (hi : Function.Injective f') (hc : Constants q f') :
    Torsor (minus π F w) (fromCone hL) f' := by
  obtain ⟨hf,hff,hg⟩ := finite_fppf hπ hL hi hc
  refine ⟨hf,hff,hg,?_,?_⟩
  · intro R _ _ p u hu
    obtain ⟨p',he,hv⟩ := hL.moveSum hπ hc p hu Finset.univ
    have hh : values (p'.comp (fromCone hL)) = values (p.comp (fromCone hL)) + u := by
      apply LinearMap.ext
      intro b
      rw [LinearMap.add_apply,hv,q.expansion hu b]
    exact ⟨p',⟨hh,he⟩,fun _ h => hg.ext (h.2.trans he.symm) (h.1.trans hh.symm)⟩
  intro R _ _ p p' he
  exact ⟨_,⟨transit hπ hL hc he,sub_eq_iff_eq_add'.mp rfl⟩,
    fun _ h => (sub_eq_iff_eq_add'.mpr h.2).symm⟩

end PhaseTwo.ManuscriptOrbit.LieTranslation
