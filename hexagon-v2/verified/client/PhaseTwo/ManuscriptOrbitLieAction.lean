import PhaseTwo.ManuscriptOrbitLieFlat

/-!
# Translation on arbitrary test points of both orbit rings

Each lifting derivation gives the action by one scalar of square zero.
Composing these maps realizes every element of the additive Frobenius
kernel, without requiring the orbit or the normalization to be smooth.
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

variable {f' : B →ₐ[K] L} {u : Module.Dual K Y.lie →ₗ[K] R}

namespace StableRing

def derivative (hL : StableRing q redY L) (i : Fin q.size) (a : L) : L :=
  ⟨field Y (q.lift i) a.val,hL.stable i _ a.property⟩

def moveOne (hL : StableRing q redY L) (i : Fin q.size) (p : L →ₐ[K] R)
    {c : R} (hc : c^2 = 0) : L →ₐ[K] R where
  toFun a := p a + p (hL.derivative i a) * c
  map_zero' := by
    rw [show hL.derivative i 0 = 0 from Subtype.ext (map_zero _),map_zero,zero_mul,add_zero]
  map_one' := by
    have h : hL.derivative i 1 = 0 := Subtype.ext (Y.rightRegular.deriv _).map_one_eq_zero
    rw [h,map_one,map_zero,zero_mul,add_zero]
  map_add' a b := by
    have h : hL.derivative i (a+b) = hL.derivative i a + hL.derivative i b :=
      Subtype.ext (map_add _ _ _)
    rw [h,map_add,map_add,add_mul,add_add_add_comm]
  map_mul' a b := by
    have h : hL.derivative i (a*b) = a * hL.derivative i b + b * hL.derivative i a :=
      Subtype.ext (field_product _ _ _)
    rw [h,map_add,map_mul,map_mul,map_mul]
    linear_combination -p (hL.derivative i a) * p (hL.derivative i b) * hc
  commutes' k := by
    have h : hL.derivative i (algebraMap K L k) = 0 := Subtype.ext (field_scalar _ _)
    rw [h,map_zero,zero_mul,add_zero,AlgHom.commutes]

omit [Algebra.FiniteType K B] [Algebra.FiniteType K C] in
theorem moveOne_fixed (hL : StableRing q redY L) (hc : Constants q f')
    (i : Fin q.size) (p : L →ₐ[K] R) {c : R} (h : c^2 = 0) :
    (hL.moveOne i p h).comp f' = p.comp f' := by
  apply AlgHom.ext
  intro b
  have hz : hL.derivative i (f' b) = 0 := Subtype.ext ((hc _).mpr ⟨b,rfl⟩ i)
  change p (f' b) + p (hL.derivative i (f' b)) * c = p (f' b)
  rw [hz,map_zero,zero_mul,add_zero]

omit [Algebra.FiniteType K C] in
theorem moveOne_value (hL : StableRing q redY L) (hπ : CentralIsogeny π)
    (i : Fin q.size) (p : L →ₐ[K] R) {c : R} (h : c^2 = 0) (b : Module.Dual K Y.lie) :
    values ((hL.moveOne i p h).comp (fromCone hL)) b =
      values (p.comp (fromCone hL)) b + b (Y.model.ad y.val (q.lift i)) • c := by
  let a := fromCone hL (Y.polyD.restrict (Y.model.linear b))
  have hz : hL.derivative i a = algebraMap K L (b (Y.model.ad y.val (q.lift i))) :=
    Subtype.ext (field_linear redY hπ (q.mem i).1 b)
  change p a + p (hL.derivative i a) * c = p a + _
  rw [hz,AlgHom.commutes,Algebra.smul_def]

omit [Algebra.FiniteType K B] [Algebra.FiniteType K C] in
theorem moveSum (hL : StableRing q redY L) (hπ : CentralIsogeny π) (hc : Constants q f')
    (p : L →ₐ[K] R) (hu : first (minus π F w) u) (s : Finset (Fin q.size)) :
    ∃ p' : L →ₐ[K] R, p'.comp f' = p.comp f' ∧
      ∀ b, values (p'.comp (fromCone hL)) b =
        values (p.comp (fromCone hL)) b + ∑ i ∈ s, b (Y.model.ad y.val (q.lift i)) • u (q.form i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨p,rfl,fun _ => by rw [Finset.sum_empty,add_zero]⟩
  | @insert i s hi ih =>
    obtain ⟨p',hp',he⟩ := ih
    refine ⟨hL.moveOne i p' (hu.2 (q.form i)), (hL.moveOne_fixed hc i p' _).trans hp',fun b => ?_⟩
    rw [hL.moveOne_value hπ,he,Finset.sum_insert hi,add_assoc,add_comm _ (b _ • _)]

end StableRing

end PhaseTwo.ManuscriptOrbit.LieTranslation
