import PhaseTwo.ManuscriptOrbitLieCommuting

/-!
# Infinitesimal invariance suffices for the entire fiber group

On either orbit ring the common kernel of the lifting derivations is
exactly the fixed algebra for the preimage of the lower stabilizer.
The proof uses arbitrary-algebra realizations of central translations.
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

theorem field_vanishes (red : G.Reductive) (redY : Y.Reductive)
    (he : lieImage π y = x) (hk : π.tangent (Y.model.ad y.val v) = 0)
    {a : A} (ha : Translation.Fixed (fiber red π x).incl a) : field Y v a = 0 := by
  obtain ⟨g,hg⟩ := linear_element redY v (eps_sq (K := K))
  have hh : g ∈ ((fiber red π x).incl.point (R := Trunc K 2)).range := by
    rw [SubgroupEquations.range,fiber_iff red redY he]
    exact ManuscriptLate.ConeDescent.projection (hg.kernel eps_sq hk redY)
  obtain ⟨u,hu⟩ := hh
  apply Y.separating_of_smooth redY.smooth
  intro f
  have h := ha (Trunc K 2) (base (Trunc K 2) f) u
  rw [hu,hg.translate,add_eq_left] at h
  apply eps_cancel
  rw [map_zero,map_zero,zero_mul]
  exact h

theorem same_coset {a : A} (ha : a ∈ normal redY y) (g h z : Y.Point R)
    (he : diff redY y g = diff redY y h) : (z*g).eval a = (z*h).eval a := by
  rw [diff,diff,sub_left_inj] at he
  have hh := (pos_cancel redY y h g).mpr (values_ext he)
  have h' := (invariant_lie redY y a).mp ha R (h⁻¹*g) hh (z*h)
  rwa [mul_assoc,mul_inv_cancel_left] at h'

theorem Frame.fixed (q : Frame y (minus π F w)) (red : G.Reductive) (redY : Y.Reductive)
    (hπ : CentralIsogeny π) (he : lieImage π y = x) (hb : Bounds redY π y F w)
    {a : A} (ha : a ∈ normal redY y) :
    Translation.Fixed (fiber red π x).incl a ↔ ∀ i, field Y (q.lift i) a = 0 := by
  constructor
  · exact fun h i => field_vanishes red redY he (q.mem i).1 h
  intro h R _ _ z d
  let g := (fiber red π x).incl.point d
  have hg : g ∈ (fiber red π x).points R := by
    rw [← SubgroupEquations.range]
    exact ⟨d,rfl⟩
  obtain ⟨u,hu,hu'⟩ := q.realize redY hπ (hb.upper _ (difference_kernel redY hπ he hg))
  exact (same_coset ha g u z hu.symm).trans (hu' a h z)

theorem Frame.projection (q : Frame y (minus π F w)) (red : G.Reductive)
    (redY : Y.Reductive) (hπ : CentralIsogeny π) (he : lieImage π y = x)
    (hb : Bounds redY π y F w) (a : normal redY y) :
    (∀ i, field Y (q.lift i) a.val = 0) ↔ a ∈ (inclusion red redY he).range := by
  rw [← q.fixed red redY hπ he hb a.property,fixed_iff red hπ]
  exact ⟨fun ⟨b,h⟩ => ⟨b,Subtype.ext h⟩,fun ⟨b,h⟩ => ⟨b,congrArg Subtype.val h⟩⟩

end PhaseTwo.ManuscriptOrbit.LieTranslation
