import PhaseTwo.ManuscriptOrbitLieQuotient
import PhaseTwo.ManuscriptOrbitTranslationNakayama
import PhaseTwo.SpanLieImage
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Equality of every fiber forces the finite step to be an isomorphism

The linear equations of a cone allow the tangent condition to be
applied simultaneously to all its fibers. Nakayama's lemma gives
a conductor element at each point. Lying over then gives surjectivity.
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

open CharTwo.OrbitOpen _root_.PhaseTwo.ManuscriptTransfer

theorem all_fibers [IsAlgClosed K] [Algebra.FiniteType K A]
    {i : C →ₐ[K] B} {j : B →ₐ[K] A}
    (hi : i.toRingHom.Finite) (hj : Fppf j.toRingHom)
    (hm : (j.comp i).toRingHom.Finite) (hinj : Function.Injective (j.comp i))
    (h : ∀ {R : Type} [CommRing R] [Algebra K R] (p p' : A →ₐ[K] R),
      p.comp (j.comp i) = p'.comp (j.comp i) → p.comp j = p'.comp j) :
    Function.Surjective i := by
  let I := (conductorIdeal i).map (j.comp i).toRingHom
  have h1 : (1 : A) ∈ I.radical := by
    rw [← Vertex.vanishes_iff_radical K]
    intro x hx
    obtain ⟨c,hc,he⟩ := Translation.fiber_conductor hi hj x fun p => h p _
    have hh : x (j (i c)) = 0 := hx (Ideal.mem_map_of_mem (j.comp i).toRingHom hc)
    rw [map_one,← he,hh]
  obtain ⟨n,hn⟩ := h1
  rw [one_pow] at hn
  have ht : conductorIdeal i = ⊤ := (Ideal.map_eq_top_iff _ hinj hm.to_isIntegral).mp
    (I.eq_top_iff_one.mpr hn)
  have hu := (conductorIdeal i).eq_top_iff_one.mp ht
  intro b
  have hb : i 1 * b ∈ i.range := hu b
  rw [map_one,one_mul] at hb
  exact hb

end PhaseTwo.ManuscriptOrbit.LieTranslation
